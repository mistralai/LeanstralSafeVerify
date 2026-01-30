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

# Remove .lake folders
echo "Removing .lake folders..."
rm -rf .lake

# Update lake
echo "Running lake update..."
lake update

# Build the project in the root folder
echo "Building project in root folder..."
lake build

# Run tests
echo "Running tests..."
./test.sh

echo "Lean version updated successfully to $NEW_VERSION!"
