import json
import sys

BASE = 18446744073709551610
COUNT = 4

for tick in range(COUNT):
    row = {
        "tick": tick,
        "state": {
            "counter": str(BASE + tick),
            "signed_delta": str(tick - 2),
            "ratio": tick / 4,
            "active": tick >= 2,
        },
    }
    sys.stdout.write(json.dumps(row, separators=(",", ":")) + "\n")

sys.stdout.write(json.dumps({"end": COUNT}, separators=(",", ":")) + "\n")
