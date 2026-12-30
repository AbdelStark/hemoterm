#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname "$0")/.." && pwd)
cd "$root"
workspace_backup=$(mktemp)
lock_backup=$(mktemp)
cp workspace.blood "$workspace_backup"
cp package.lock "$lock_backup"
trap 'mv "$workspace_backup" workspace.blood; mv "$lock_backup" package.lock' EXIT

cat > workspace.blood <<'EOF'
Workspace {
    members: ["tui", "tx", "session", "agent"]
    toolchain: "0.0.28"
}
EOF

blood pkg lock
blood check
blood lint
blood test
