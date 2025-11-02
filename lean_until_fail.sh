#!/bin/bash

if [ "$#" -lt 1 ] || [ "$#" -gt 2 ]; then
    echo "Usage: $0 <tool-version> [start-lean_version]"
    echo "Example: $0 mytool v4.5.0"
    exit 1
fi

TOOL_VERSION="$1"
START_LEAN_VERSION="$2"

GITHUB_TOKEN="${GITHUB_TOKEN:-$(cat ~/.github_token 2>/dev/null)}"
if [ -z "$GITHUB_TOKEN" ]; then
    echo "Error: GitHub token not found. Set GITHUB_TOKEN environment variable or create ~/.github_token."
    exit 1
fi


# Fetch all tags for a given repo
fetch_tags() {
    local repo=$1
    local all_tags=()
    local page=1
    while true; do
        response=$(curl -s -H "Authorization: token $GITHUB_TOKEN" "https://api.github.com/repos/$repo/tags?per_page=100&page=$page")
        # Check if response is valid JSON and not empty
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

# Main script
lean_versions=$(fetch_tags "leanprover/lean4")
mathlib_versions=$(fetch_tags "leanprover-community/mathlib4")

# Save to temporary files for comparison
lean_file=$(mktemp)
mathlib_file=$(mktemp)
trap 'rm -f "$lean_file" "$mathlib_file"' EXIT
echo "$lean_versions" > "$lean_file"
echo "$mathlib_versions" > "$mathlib_file"

# Find intersection (versions present in both)
common_versions=$(grep -F -x -f "$lean_file" "$mathlib_file" | sort -Vr)

if [ -z "$common_versions" ]; then
    echo "No common versions found."
    exit 1
fi
echo "Common versions:" 
echo $common_versions

# Filter versions if start-lean_version is provided
filtered_versions=()
if [ -n "$START_LEAN_VERSION" ]; then
    echo "Filtering versions ≤ $START_LEAN_VERSION..."
    for version in $common_versions; do
        # Compare versions using sort -V (natural sort for versions)
        if [ "$(printf '%s\n' "$version" "$START_LEAN_VERSION" | sort -V | head -n1)" = "$version" ]; then
            filtered_versions+=("$version")
        fi
    done
    if [ ${#filtered_versions[@]} -eq 0 ]; then
        echo "No versions ≤ $START_LEAN_VERSION found."
        exit 1
    fi
    echo "Filtered versions (≤ $START_LEAN_VERSION):"
    echo "${filtered_versions[@]}"
else
    filtered_versions=($common_versions)
    echo "Testing all Lean4/Mathlib4 versions from newest to oldest."
fi

echo "--------------------------------------------------"

for version in "${filtered_versions[@]}"; do
    echo "Trying Lean/Mathlib version: $version"
    if ! ./set_lean.sh "$version"; then
        echo "Failed to set Lean version $version"
        break
    fi

    echo "Running tests for $version..."
    if ! ./test.sh; then
        echo "Tests failed for Lean/Mathlib version $version"
        exit 1
    fi

    echo "Tests passed for Lean/Mathlib version $version"
    tag_name="${TOOL_VERSION}-lean-${version#v}"
    # Git commit and tag
    echo "Creating git tag: $tag_name"
    git add .
    git commit -m $tag_name
    git tag "$tag_name"
    git push origin "$tag_name"
    echo "--------------------------------------------------"
done

echo "All tested versions passed and tagged."
