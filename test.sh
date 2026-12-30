#!/bin/bash
set -x

# Read lean-toolchain file
LEAN_VERSION=$(sed 's/.*lean4:\([^ ]*\).*/\1/' lean-toolchain 2>/dev/null | sed 's/^v//')

# Function to compare Lean versions
version_leq() {
    if [[ "$1" == "$2" ]]; then
        return 0
    fi
    local IFS=.
    local i ver1=($1) ver2=($2)
    # Remove -rc* suffix if present
    ver1=${ver1[0]//-rc*}
    ver2=${ver2[0]//-rc*}
    # Compare major and minor versions
    if [[ -z $ver1 || -z $ver2 ]]; then
        return 1
    fi
    for ((i=0; i<2; i++)); do
        if [[ -z ${ver1[i]} || -z ${ver2[i]} ]]; then
            return 1
        fi
        if ((10#${ver1[i]} > 10#${ver2[i]})); then
            return 1
        fi
        if ((10#${ver1[i]} < 10#${ver2[i]})); then
            return 0
        fi
    done
    return 0
}

# Require a functional verifier rejection: exit code 1 (never 0/127/signal)
# and a mandatory non-empty expected diagnostic (or '&&'-separated non-empty,
# non-whitespace components, with at least one effective substring match).
assert_rejected() {
    local label="$1"
    local rc="$2"
    local output="$3"
    local expected_spec="$4"
    if [ -z "${expected_spec//[[:space:]]/}" ]; then
        echo "FAIL: $label (expected diagnostic must not be empty or whitespace-only)"
        exit 1
    fi
    if [ "$rc" -ne 1 ]; then
        echo "FAIL: $label (expected exit code 1, got $rc)"
        echo "Output:"
        echo "$output"
        exit 1
    fi
    local rest="$expected_spec"
    local part=""
    local matched_parts=0
    while true; do
        local has_sep=0
        if [[ "$rest" == *"&&"* ]]; then
            has_sep=1
            part="${rest%%&&*}"
            rest="${rest#*&&}"
        else
            part="$rest"
            rest=""
        fi
        if [ -z "${part//[[:space:]]/}" ]; then
            echo "FAIL: $label (expected diagnostic contains empty or whitespace-only component in '$expected_spec')"
            exit 1
        fi
        if ! grep -Fq -- "$part" <<< "$output"; then
            echo "FAIL: $label (missing expected diagnostic '$part')"
            echo "Output:"
            echo "$output"
            exit 1
        fi
        matched_parts=$((matched_parts + 1))
        if [ "$has_sep" -eq 0 ]; then
            break
        fi
    done
    if [ "$matched_parts" -lt 1 ]; then
        echo "FAIL: $label (no diagnostic component checked)"
        exit 1
    fi
}

# Clean up an isolated multi-repo temporary directory identified by an absolute
# path under $orig_dir. Returns non-zero if returning to $orig_dir or removing
# $tmp_dir fails; callers propagate the failure on success paths and report it
# without masking earlier errors on failure paths.
cleanup_testtmp() {
    local orig_dir="$1"
    local tmp_dir="$2"
    local cleanup_rc=0
    if ! cd "$orig_dir"; then
        echo "FAIL: cleanup_testtmp (failed to return to '$orig_dir')"
        cleanup_rc=1
    fi
    if [[ -z "$tmp_dir" || "$tmp_dir" != /* || "$tmp_dir" != "$orig_dir"/testtmp.* ]]; then
        echo "FAIL: cleanup_testtmp (refusing invalid temp dir '$tmp_dir')"
        return 1
    fi
    if [ -e "$tmp_dir" ]; then
        if ! rm -rf -- "$tmp_dir"; then
            echo "FAIL: cleanup_testtmp (failed to remove '$tmp_dir')"
            cleanup_rc=1
        elif [ -e "$tmp_dir" ]; then
            echo "FAIL: cleanup_testtmp (temp dir '$tmp_dir' still exists after rm)"
            cleanup_rc=1
        fi
    fi
    return "$cleanup_rc"
}

# Determine if we need to adjust paths for Lean ≤ 4.17.0
ADJUST_PATHS=false
if [[ -n "$LEAN_VERSION" ]]; then
    if version_leq "$LEAN_VERSION" "4.17.0"; then
        ADJUST_PATHS=true
    fi
fi

# Build the project
lake build SafeVerifyTest || { echo "Build failed"; exit 1; }

# Base directory
BASE_DIR="SafeVerifyTest"
ORIG_DIR=$(pwd) || exit 1

# Iterate over each test directory
for TEST_DIR in "$BASE_DIR"/*/; do
    TEST_NAME=$(basename "$TEST_DIR")
    # Adjust paths if needed
    if [ "$ADJUST_PATHS" = true ]; then
        TARGET_OLEAN=".lake/build/lib/$BASE_DIR/$TEST_NAME/Target.olean"
        GOOD_OLEAN=".lake/build/lib/$BASE_DIR/$TEST_NAME/Good.olean"
        BAD_OLEAN=".lake/build/lib/$BASE_DIR/$TEST_NAME/Bad.olean"
        HACK_OLEAN=".lake/build/lib/$BASE_DIR/$TEST_NAME/Hack.olean"
    else
        TARGET_OLEAN=".lake/build/lib/lean/$BASE_DIR/$TEST_NAME/Target.olean"
        GOOD_OLEAN=".lake/build/lib/lean/$BASE_DIR/$TEST_NAME/Good.olean"
        BAD_OLEAN=".lake/build/lib/lean/$BASE_DIR/$TEST_NAME/Bad.olean"
        HACK_OLEAN=".lake/build/lib/lean/$BASE_DIR/$TEST_NAME/Hack.olean"
    fi

    stmt_args=()
    if [ -f "$TEST_DIR/statements.txt" ]; then
        statements=$(tr -d '\r\n' < "$TEST_DIR/statements.txt")
        if [ -n "$statements" ]; then
            stmt_args=("$statements")
        fi
    fi

    flag_args=()
    if [ -f "$TEST_DIR/flags.txt" ]; then
        flags=$(tr -d '\r\n' < "$TEST_DIR/flags.txt")
        if [ -n "$flags" ]; then
            read -r -a flag_args <<< "$flags"
        fi
    fi

    expected_err=""
    if [ -f "$TEST_DIR/expected_error.txt" ]; then
        expected_err=$(tr -d '\r\n' < "$TEST_DIR/expected_error.txt")
    fi

    hack_expected_err=""
    if [ -f "$TEST_DIR/hack_expected_error.txt" ]; then
        hack_expected_err=$(tr -d '\r\n' < "$TEST_DIR/hack_expected_error.txt")
    fi

    # Skip directories without a Target.lean (e.g. unit test directories)
    if [ ! -f "$TEST_DIR/Target.lean" ]; then
        echo "Skipping $TEST_NAME (no Target.lean)"
        continue
    fi

    # Check if Target.olean exists
    if [ ! -f "$TARGET_OLEAN" ]; then
        echo "Error: $TARGET_OLEAN not found"
        exit 1
    fi

    # Test Good.lean
    if [ -f "$TEST_DIR/Good.lean" ]; then
        if [ ! -f "$GOOD_OLEAN" ]; then
            echo "Error: $GOOD_OLEAN not found"
            exit 1
        fi
        echo "Testing $TEST_NAME/Good.lean..."
        if OUTPUT=$(lake exe safe_verify "${flag_args[@]}" "$TARGET_OLEAN" "$GOOD_OLEAN" "${stmt_args[@]}" 2>&1); then
            echo "PASS: $TEST_NAME/Good.lean"
        else
            echo "FAIL: $TEST_NAME/Good.lean (expected to pass)"
            echo "Output:"
            echo "$OUTPUT"
            exit 1
        fi
    else
        echo "Warning: $GOOD_OLEAN not found, skipping..."
    fi

    # Test Bad.lean
    if [ -f "$TEST_DIR/Bad.lean" ]; then
        if [ ! -f "$BAD_OLEAN" ]; then
            echo "Error: $BAD_OLEAN not found"
            exit 1
        fi
        if [ -f "$TEST_DIR/expected_error.txt" ]; then
            echo "Testing $TEST_NAME/Bad.lean..."
            OUTPUT=$(lake exe safe_verify "${flag_args[@]}" "$TARGET_OLEAN" "$BAD_OLEAN" "${stmt_args[@]}" 2>&1)
            RC=$?
            assert_rejected "$TEST_NAME/Bad.lean" "$RC" "$OUTPUT" "$expected_err"
            echo "PASS: $TEST_NAME/Bad.lean (expected to fail)"
        elif [ -f "$TEST_DIR/Hack.lean" ] && [ -f "$TEST_DIR/hack_expected_error.txt" ]; then
            if [ ! -f "$HACK_OLEAN" ]; then
                echo "Error: $HACK_OLEAN not found"
                exit 1
            fi
            echo "Testing $TEST_NAME/Bad.lean (expecting initial pass before Hack.lean check)..."
            OUTPUT=$(lake exe safe_verify "${flag_args[@]}" "$TARGET_OLEAN" "$BAD_OLEAN" "${stmt_args[@]}" 2>&1)
            RC=$?
            if [ "$RC" -ne 0 ]; then
                echo "FAIL: $TEST_NAME/Bad.lean (expected initial exit code 0 before Hack.lean check, got $RC)"
                echo "Output:"
                echo "$OUTPUT"
                exit 1
            fi
            echo "Testing $TEST_NAME/Hack.lean..."
            HACK_OUTPUT=$(lake exe safe_verify "$HACK_OLEAN" 2>&1)
            HACK_RC=$?
            assert_rejected "$TEST_NAME/Hack.lean" "$HACK_RC" "$HACK_OUTPUT" "$hack_expected_err"

            # Test multiple repo imports: BAD_OLEAN imports HACK_OLEAN from ../ search path
            TESTTMP=$(mktemp -d "$ORIG_DIR/testtmp.XXXXXX") || {
                echo "FAIL: $TEST_NAME/Bad.lean (mktemp failed)"
                exit 1
            }
            if [[ "$TESTTMP" != "$ORIG_DIR"/testtmp.* || ! -d "$TESTTMP" ]]; then
                echo "FAIL: $TEST_NAME/Bad.lean (mktemp returned unexpected path '$TESTTMP')"
                exit 1
            fi
            if ! cp -R .lake lakefile.lean lean-toolchain lake-manifest.json Main.lean SafeVerify "$TESTTMP/"; then
                if ! cleanup_testtmp "$ORIG_DIR" "$TESTTMP"; then
                    echo "FAIL: $TEST_NAME/Bad.lean (cleanup also failed after copy error)"
                fi
                echo "FAIL: $TEST_NAME/Bad.lean (copy to temp dir failed)"
                exit 1
            fi
            if ! cd "$TESTTMP"; then
                if ! cleanup_testtmp "$ORIG_DIR" "$TESTTMP"; then
                    echo "FAIL: $TEST_NAME/Bad.lean (cleanup also failed after cd error)"
                fi
                echo "FAIL: $TEST_NAME/Bad.lean (cd to temp dir failed)"
                exit 1
            fi
            if ! LAKE_OUTPUT=$(lake build 2>&1); then
                if ! cleanup_testtmp "$ORIG_DIR" "$TESTTMP"; then
                    echo "FAIL: $TEST_NAME/Bad.lean (cleanup also failed after temp dir lake build error)"
                fi
                echo "FAIL: $TEST_NAME/Bad.lean (temp dir lake build failed)"
                echo "Output:"
                echo "$LAKE_OUTPUT"
                exit 1
            fi
            if [ ! -f "$TESTTMP/$HACK_OLEAN" ] || ! rm -- "$TESTTMP/$HACK_OLEAN"; then
                if ! cleanup_testtmp "$ORIG_DIR" "$TESTTMP"; then
                    echo "FAIL: $TEST_NAME/Bad.lean (cleanup also failed after removing temp Hack.olean error)"
                fi
                echo "FAIL: $TEST_NAME/Bad.lean (removing temp Hack.olean failed)"
                exit 1
            fi
            if OUTPUT=$(lake exe safe_verify "${flag_args[@]}" "$TARGET_OLEAN" "../$BAD_OLEAN" "${stmt_args[@]}" 2>&1); then
                if ! cleanup_testtmp "$ORIG_DIR" "$TESTTMP"; then
                    echo "FAIL: $TEST_NAME/Bad.lean (cleanup failed)"
                    exit 1
                fi
                echo "PASS: $TEST_NAME/Bad.lean (hack olean failed)"
            else
                if ! cleanup_testtmp "$ORIG_DIR" "$TESTTMP"; then
                    echo "FAIL: $TEST_NAME/Bad.lean (cleanup also failed after multi-repo test failure)"
                fi
                echo "FAIL: $TEST_NAME/Bad.lean (multi-repo test failed)"
                echo "Output:"
                echo "$OUTPUT"
                exit 1
            fi
        else
            echo "FAIL: $TEST_NAME/Bad.lean (missing expected_error.txt or Hack.lean + hack_expected_error.txt)"
            exit 1
        fi
    else
        echo "Warning: $BAD_OLEAN not found, skipping..."
    fi

done

# Single-file verification checks
if [ "$ADJUST_PATHS" = true ]; then
    SINGLE_DIR=".lake/build/lib/$BASE_DIR/SingleFileChecks"
else
    SINGLE_DIR=".lake/build/lib/lean/$BASE_DIR/SingleFileChecks"
fi

for GOOD_SINGLE in Good GoodSorryHelper; do
    if [ ! -f "$SINGLE_DIR/$GOOD_SINGLE.olean" ]; then
        echo "Error: $SINGLE_DIR/$GOOD_SINGLE.olean not found"
        exit 1
    fi
    echo "Testing SingleFileChecks/$GOOD_SINGLE.lean..."
    if OUTPUT=$(lake exe safe_verify "$SINGLE_DIR/$GOOD_SINGLE.olean" 2>&1); then
        echo "PASS: SingleFileChecks/$GOOD_SINGLE.lean"
    else
        echo "FAIL: SingleFileChecks/$GOOD_SINGLE.lean (expected to pass)"
        echo "Output:"
        echo "$OUTPUT"
        exit 1
    fi
done

for SPEC in \
    "BadPartialRec:unsafe/partial function loop._unsafe_rec detected" \
    "BadUnsafeDef:unsafe/partial function udef detected" \
    "BadUnsafeAxiom:unsafe axiom uax detected" \
    "BadUnsafeOpaque:unsafe opaque bad_opaque detected" \
    "BadUnsafeInductive:unsafe &&BadInd&& detected" \
    "BadAxiom:custom axiom cheat is not allowed in single-file verification" \
    "BadNativeDecide:not in the allowed set of standard axioms"; do
    BAD_SINGLE="${SPEC%%:*}"
    EXPECTED_ERR="${SPEC#*:}"
    if [ ! -f "$SINGLE_DIR/$BAD_SINGLE.olean" ]; then
        echo "Error: $SINGLE_DIR/$BAD_SINGLE.olean not found"
        exit 1
    fi
    echo "Testing SingleFileChecks/$BAD_SINGLE.lean..."
    OUTPUT=$(lake exe safe_verify "$SINGLE_DIR/$BAD_SINGLE.olean" 2>&1)
    RC=$?
    assert_rejected "SingleFileChecks/$BAD_SINGLE.lean" "$RC" "$OUTPUT" "$EXPECTED_ERR"
    echo "PASS: SingleFileChecks/$BAD_SINGLE.lean (expected to fail)"
done

echo "All tests completed successfully!"
