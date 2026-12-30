"""Ask Lean to check possible uses of sorry or admit in tracked source files."""

import json
from pathlib import Path
import re
import subprocess
import sys

# Lake configuration is not a library module. The two comparator inputs are
# intentionally statements with holes. Only exclude these exact root paths.
excluded = {"lakefile.lean", "Challenge.lean", "ChallengeThomason.lean"}
tracked = subprocess.check_output(["git", "ls-files", "-z", "--", "*.lean"])
candidates = re.compile(rb"\b(?:sorry|admit|sorryAx)\b")
count = 0
failed = False
for name in tracked.decode().split("\0"):
    if not name or name in excluded:
        continue
    count += 1
    if not candidates.search(Path(name).read_bytes()):
        continue
    # Lean distinguishes comments and literal text from terms in interpolated
    # strings. 'lake lean' first builds the imports of the file being checked.
    result = subprocess.run(
        ["lake", "lean", f"./{name}", "--", "--json"],
        stdout=subprocess.PIPE, text=True,
    )
    if result.returncode:
        print(result.stdout, file=sys.stderr)
        sys.exit(result.returncode)
    for line in result.stdout.splitlines():
        if not line.startswith("{"):
            continue
        msg = json.loads(line)
        if msg.get("kind") == "hasSorry":
            print(f"{name}:{msg['pos']['line']}: {msg['data']}", file=sys.stderr)
            failed = True
if not count:
    sys.exit("No tracked Lean sources found")
if failed:
    sys.exit(1)
print(f"Checked {count} Lean source files for unfinished proofs.")
