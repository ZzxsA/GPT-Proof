# GPT-Proof maintenance

- Read [the catalogue](CATALOG.md), [submission policy](CONTRIBUTING.md) and relevant entries in [the registry](registry.json) before changing research materials.
- Research, checks, citations and organization may proceed independently. Only the owner can authorize a submission or revision of an already submitted manuscript. A `ready` record is awaiting that decision.
- Preserve locked files, credits, timestamps and all prior versions. Work on extensions separately and cite the exact earlier versions. Keep private submission details out of Git.
- Maintain the registry for new materials. Regenerate the navigation with `python3 -B tools/catalog.py build` and check it with `python3 -B tools/catalog.py check`. Use `--history` with a full clone.
