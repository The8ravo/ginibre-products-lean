# Read-only Main dependency inspection

Run only after the full fresh build in `C:\Users\Guangyi Zou\Desktop\product RMT` has completed successfully. Do not run while its libraries are being replaced.

From the workspace `C:\Users\Guangyi Zou\Documents\Codex\2026-10-14\tr`, run:

```powershell
& '.\reviews\ginibre-minor-revision-2026-10-17\marked-vertices\kernel-inspector\RunMarkedKernelPaths.ps1' -FreshBuildSucceeded
```

The script reads the completed project libraries and compiles only its small helper inside this review. It does not run a project build, copy files into the project, invoke Lake, or modify project sources or libraries. It records before/after hashes of the relevant project inputs and rejects a result if one changes during inspection.

The output is `../verification/marked-main-kernel-paths.json`, with a complete execution log next to it. Each of `GinibreProducts.mainTheorem` and `GinibreProducts.mainSupremum` must have an actual declaration-value/proof-expression path to all ten required targets:

- `ActualPositiveCounts.positiveDefectCounts`;
- the retained graph-class count and classwise regrouping;
- the per-fully-contracted-class cardinal pushforward;
- its explicit fibre equivalence;
- `project_classIndex` and the retained-quotient projection;
- the genuine retained `classIndex` and `retainedIsomorphismSetoid`;
- the actual retained-core extraction.

The search ignores import-graph edges. Every required path is checked against constants occurring in declaration values, including theorem proof terms. As usual for expressions, lambda and let type annotations within a value count as part of that expression. A separate type-plus-value path is also recorded; a path available only in a declaration's type cannot pass a required target. Each reported edge is labelled by its occurrence source.

The arbitrary-weight identity and retained-class canonicity comparison theorems are reported as supporting properties. They are imported explicitly for inspection, and their presence does not satisfy any required proof dependency. A separately proved canonicity property need not itself occur in the unweighted main counting proof.

The standalone helper self-test uses `import Lean` only, with no project import. It checks recovery of a three-node expression path, inspection of theorem proof values, and rejection of a merely present, unused declaration. The exact inspector also passed an isolated synthetic fixture test: twenty required paths were found, and unused supporting declarations had no proof paths. Those synthetic modules are stored only in `self-test-fixture-build`, which the real runner never adds to its library search paths. These test logs are separate from the post-build project inspection and certify no fact about the real main theorem.
