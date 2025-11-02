#!/bin/bash

# Script to update Lean version
# Usage: ./update_lean_version.sh <new_version>
# Example: ./update_lean_version.sh v4.21.0
#


set -e  # Exit immediately if a command exits with a non-zero status

if [[ "$#" -lt 1 || "$#" -gt 1 ]]; then
    echo "Usage: $0 <new_version>"
    echo "Example: $0 v4.21.0"
    exit 1
fi

NEW_VERSION="$1"


# Update main lean-toolchain
echo "Updating main lean-toolchain..."
echo "leanprover/lean4:$NEW_VERSION" > lean-toolchain

# Update version in lakefile.lean
echo "Updating mathlib revision in lakefile.lean..."
if [[ "$NEW_VERSION" == "v4.9.0-rc1" ]]; then
    echo "v4.9.0-rc1, replacing with commit instead"
    export MATHLIB_VERSION="d1d1e4b72c6e009edd97cabe1d661b021fe8eeae"
elif [[ "$NEW_VERSION" == "v4.9.0-rc2" ]]; then
    echo "v4.9.0-rc2, replacing with commit instead"
    export MATHLIB_VERSION="dc44afb4353b441dfdbca70458574c5b4be98b32"
else
    export MATHLIB_VERSION=$NEW_VERSION
fi
# Update version in lakefile.lean (cross-platform sed)
if [[ "$OSTYPE" == "darwin"* ]]; then
    # macOS/BSD sed
    sed -i '' "s|@ \".*\"|@ \"$MATHLIB_VERSION\"|" lakefile.lean
else
    # GNU sed (Linux)
    sed -i "s|@ \".*\"|@ \"$MATHLIB_VERSION\"|" lakefile.lean
fi


# Remove .lake folders
echo "Removing .lake folders..."
rm -rf .lake

# Update lake
echo "Running lake update..."
lake update

# Build the project in the root folder
echo "Building project in root folder..."
lake exe cache get
lake build

# Run tests
echo "Running tests..."
./test.sh

echo "Lean version updated successfully to $NEW_VERSION!"
