#!/bin/bash
# Dry-run version of lean_until_fail.sh.
# Iterates through Lean 4 versions (newest to oldest), building and
# running tests for each. Unlike lean_until_fail.sh, this does NOT
# create git commits, tags, or push anything — it only checks that
# the code compiles and tests pass.
#
# Use this to verify compatibility before tagging a release.

if [ "$#" -gt 1 ]; then
    echo "Usage: $0 [start-lean_version]"
    echo "Example: $0 v4.28.0-rc1"
    exit 1
fi

START_LEAN_VERSION="$1"

GITHUB_TOKEN="${GITHUB_TOKEN:-$(cat ~/.github_token 2>/dev/null)}"
if [ -z "$GITHUB_TOKEN" ]; then
    echo "Error: GitHub token not found. Set GITHUB_TOKEN environment variable or create ~/.github_token."
    exit 1
fi

fetch_tags() {
    local repo=$1
    local all_tags=()
    local page=1
    while true; do
        response=$(curl -s -H "Authorization: token $GITHUB_TOKEN" "https://api.github.com/repos/$repo/tags?per_page=100&page=$page")
        if ! jq -e '.[]?.name' <<< "$response" >/dev/null 2>&1; then
            break
        fi
        tags=$(jq -r '.[].name' <<< "$response")
        if [ -z "$tags" ]; then
            break
        fi
        while IFS= read -r tag; do
            all_tags+=("$tag")
        done < <(printf "%s\n" "$tags")
        ((page++))
    done
    printf "%s\n" "${all_tags[@]}" | grep -E '^v4\.[0-9]+\.[0-9]+(-rc[0-9]+)?$' | sort -Vr
}

lean_versions=$(fetch_tags "leanprover/lean4")

filtered_versions=()
if [ -n "$START_LEAN_VERSION" ]; then
    echo "Filtering versions ≤ $START_LEAN_VERSION..."
    for version in $lean_versions; do
        if [ "$(printf '%s\n' "$version" "$START_LEAN_VERSION" | sort -V | head -n1)" = "$version" ]; then
            filtered_versions+=("$version")
        fi
    done
    if [ ${#filtered_versions[@]} -eq 0 ]; then
        echo "No versions ≤ $START_LEAN_VERSION found."
        exit 1
    fi
else
    filtered_versions=($lean_versions)
fi

echo "Testing ${#filtered_versions[@]} Lean versions"
echo "--------------------------------------------------"

for version in "${filtered_versions[@]}"; do
    echo "Trying Lean version: $version"
    if ! ./set_lean.sh "$version"; then
        echo "FAILED to build for $version"
        break
    fi

    echo "Running tests for $version..."
    if ! ./test.sh; then
        echo "FAILED tests for $version"
        exit 1
    fi

    echo "PASSED: $version"
    echo "--------------------------------------------------"
done

echo "All tested versions passed."
