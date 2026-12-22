# Usage (from this folder):  source ./env.sh
# Keeps Lean, Lake and the Mathlib cache inside this folder.
_root="$(cd "$(dirname "${BASH_SOURCE[0]:-${(%):-%x}}")" && pwd)"
export ELAN_HOME="$_root/.tooling/elan"
export MATHLIB_CACHE_DIR="$_root/.tooling/mathlib-cache"
export XDG_CACHE_HOME="$_root/.tooling/cache"
export PATH="$ELAN_HOME/bin:$PATH"
unset _root
