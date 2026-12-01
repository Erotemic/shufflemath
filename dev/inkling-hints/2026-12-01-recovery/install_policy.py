"""Insert the standing operator policy reference without replacing AGENTS.md.

Run at the repository root. Fails safely if the expected heading is absent.
No goal-state changes and no Git staging.
"""
from pathlib import Path

ROOT = Path.cwd()
TARGET = ROOT / 'AGENTS.md'
POLICY = 'docs/standards/autonomous-goal-execution.md'
GUIDE = 'docs/planning/proof-strategies/2026-12-01-projection-recovery-and-closure.md'
HEADING = '## Active roadmap and next task\n'
BLOCK = (
    '\n- **Standing operator direction:** read '
    f'`{POLICY}`. Resolve false intermediate conjectures autonomously, '
    'continue independent open tasks instead of requesting routine decisions, '
    'and preserve the actual acceptance contract. This does not override '
    'explicit holds, hard stops, or harness approval requirements.\n'
    f'- **Latest recovery guide:** `{GUIDE}`. '
    'Distinguish projected prefix TV from full rank-permutation TV; '
    'prioritize the actual L5 operational certificate and remaining G5-G8.\n'
)


def main():
    if not TARGET.is_file() or not (ROOT / POLICY).is_file() or not (ROOT / GUIDE).is_file():
        raise SystemExit('Run from the repository root after unpacking the overlay.')
    old = TARGET.read_text(encoding='utf-8')
    if POLICY in old and GUIDE in old:
        print('Policy and recovery guide already referenced; no edit.')
        return
    if POLICY in old or GUIDE in old:
        raise SystemExit('A partial reference already exists; reconcile AGENTS.md manually.')
    if old.count(HEADING) != 1:
        raise SystemExit('Expected a unique Active roadmap heading; no file changed.')
    TARGET.write_text(old.replace(HEADING, HEADING + BLOCK, 1), encoding='utf-8')
    print('Added policy and guide references to AGENTS.md; other content preserved.')


if __name__ == '__main__':
    main()
