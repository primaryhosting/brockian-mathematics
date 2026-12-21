"""Compare two Palomar mechanical receipts, allowing a change of config path.

This compares declared inputs. It neither authenticates the reports nor runs
Lean. Obtain both records directly from their respective workflows first.
"""
import argparse
import json
from pathlib import Path
import re
import sys

FIELDS = ('challenge', 'solution', 'comparator', 'formalization',
          'lakefile', 'lake_manifest', 'license')
LIMIT = 16 * 1024 * 1024


def unique(pairs):
    values = dict(pairs)
    if len(values) != len(pairs):
        raise ValueError("duplicate field")
    return values


def require(condition, label):
    if not condition:
        raise ValueError(label)


def load_run(path):
    require(path.is_file() and not path.is_symlink(), "expected a regular report")
    with path.open('rb') as f:
        raw = f.read(LIMIT + 1)
    require(len(raw) <= LIMIT, "oversized report")
    doc = json.loads(raw.decode('utf-8'), object_pairs_hook=unique)
    require(doc['status'] == 'pass' and doc['errors'] == [], "unsuccessful check")
    kernels = doc['kernel_attempts']
    require(len(kernels) == 2 and {k['name'] for k in kernels} == {'con-ron', 'nanoda'}
            and all(k['status'] == 'accepted' and k['exit_code'] == 0 for k in kernels),
            "missing independent acceptance")
    src = doc['source']
    require(re.fullmatch(r'[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+', src['repository'])
            and re.fullmatch(r'[a-f0-9]{40}', src['commit']), "source reference")
    comparator = doc['comparator']
    config = comparator['path']
    require(config == doc['submission']['requested_paths']['comparator_config_path']
            and re.fullmatch(r'[a-zA-Z0-9_./-]+\.json', config)
            and not any(k in ('', '.', '..') for k in config.split('/')), "configuration path")
    inputs = {}
    for key in FIELDS:
        digest = doc[key]['sha256']
        require(re.fullmatch(r'[a-f0-9]{64}', digest), "digest")
        inputs[key] = (None if key == 'comparator' else doc[key]['path'], digest)
    for key in ('lean_toolchain', 'lean_toolchain_path', 'toolchain_commit',
                'project_dependencies', 'pipeline_commit'):
        require(bool(doc[key]), "missing dependency or revision")
        inputs[key] = doc[key]
    inputs['comparison'] = {k: v for k, v in comparator.items() if k != 'path'}
    names = comparator['theorem_names']
    require(isinstance(names, list) and names and len(set(names)) == len(names), "statement list")
    return {'repository': src['repository'], 'commit': src['commit'], 'config': config,
            'count': len(names), 'inputs': inputs}


def compare(old, new):
    before, after = load_run(old), load_run(new)
    require(before['repository'] == after['repository'], "different repositories")
    changes = sorted(k for k, v in before['inputs'].items() if v != after['inputs'][k])
    require(not changes, "changed input " + ", ".join(changes))
    return before, after


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original", type=Path)
    parser.add_argument("later", type=Path)
    args = parser.parse_args()
    try:
        left, right = compare(args.original, args.later)
    except (ValueError, OSError, KeyError, TypeError, RecursionError, AttributeError) as exc:
        print("Cannot establish matching inputs.", str(exc)[:200], file=sys.stderr)
        return 1
    print("Matching reported inputs for", left['count'], "statements in", left['repository'])
    for item in (left, right):
        print(item['commit'], item['config'])
    print("Report comparison only. Registration and proof replay are separate.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
