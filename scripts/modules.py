"""Use Audit.lean as the build order. Every local module must be listed exactly once."""

import re
import sys
from pathlib import Path

root = Path(sys.argv[1])
audit = root / "Audit.lean"
files = {p.stem for p in root.glob("*.lean") if p != audit}
modules = re.findall(r"`(\w+)", audit.read_text().split("#eval audit", 1)[1])
if sorted(files) != sorted(modules):
    sys.exit(f"Check the module list in {audit}. Missing or unknown modules: {files ^ set(modules)}")
print(*modules, sep="\n")
