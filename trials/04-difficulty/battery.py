"""All tasks: basic skills, composite writing and the generated length ladder."""

from composite import COMPOSITE
from ladder import COPIES, LENGTHS, PROGRAMS
from tasks import BUDGET_KEYS, ESTIMATE, SIZES_ASK, TASKS as BASIC, src


def rung(kind, length, copy, text):
    keys, ask, truth = (BUDGET_KEYS, ESTIMATE, ("portable",)) if kind == "estimate" else (
        ["ranges"], SIZES_ASK, ("explore",))
    return dict(id=f"ladder-{kind}-{length}-{copy}", skill=f"ladder-{kind}-{length}", kind="predict",
                files={"client.lor": text}, ask=src(ask), keys=keys, truth=truth)


LADDER = [rung(kind, length, copy, (PROGRAMS / f"{kind}-{length}-{copy}.lor").read_text())
          for kind, lengths in LENGTHS.items() for length in lengths for copy in range(1, COPIES + 1)]
TASKS = [*BASIC, *COMPOSITE, *LADDER]
