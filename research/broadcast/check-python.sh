#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
python3 --version
python3 -c 'if not __debug__: raise RuntimeError("Assertions must be enabled")'
for module in verify check_local check_six check_lower check_upper check_square check_threshold check_nine; do
    echo "Checking $module.py"
    python3 "$module.py"
done
echo "Python checks passed."
