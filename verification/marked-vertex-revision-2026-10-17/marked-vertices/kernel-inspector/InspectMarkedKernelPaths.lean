import GinibreProducts
import GinibreProducts.Ribbon.TraceRetainedMarkedNaturality
import KernelDependencyPaths

/-!
Run only against the completed fresh project build. This command reads the
elaborated environment and prints a small JSON path report. It adds no
production declarations and never writes into the project checkout.
-/

open Lean Elab Command MarkedKernelPaths in
run_cmd do
  let env ← getEnv
  let roots : Array Name := #[``GinibreProducts.mainTheorem, ``GinibreProducts.mainSupremum]
  let required : Array Name := #[
    ``GinibreProducts.ActualPositiveCounts.positiveDefectCounts,
    ``GinibreProducts.Ribbon.TraceRetainedClassFibre.connectedGraphDefectCount_eq_sum_classFibres,
    ``GinibreProducts.Ribbon.TraceRetainedClassFibre.sum_retainedFibres_eq_sum_fullySuppressedFibres,
    ``GinibreProducts.Ribbon.TraceRetainedClassFibre.card_fullySuppressedFibre_eq_sum_retainedFibres,
    ``GinibreProducts.Ribbon.TraceRetainedClassFibre.fullySuppressedFibreEquiv,
    ``GinibreProducts.Ribbon.TraceRetainedClassFibre.project_classIndex,
    ``GinibreProducts.Ribbon.ActualMapClass.projectRetainedMapIndex,
    ``GinibreProducts.Ribbon.TraceRetainedClassFibre.classIndex,
    ``GinibreProducts.Ribbon.ActualMapClass.retainedIsomorphismSetoid,
    ``GinibreProducts.Ribbon.TraceRetainedMarkedCore.extract]
  let supporting : Array Name := #[
    ``GinibreProducts.Ribbon.TraceRetainedClassFibre.sum_fullySuppressedFibre_eq_sum_retainedFibres,
    ``GinibreProducts.Ribbon.MarkedFlagSuppressionReduction.order_independent,
    ``GinibreProducts.Ribbon.TraceRetainedMarkedCore.exists_markedComparison,
    ``GinibreProducts.Ribbon.TraceRetainedMarkedCore.retained_standardCharts_class_eq]
  let mut rows : Array Json := #[]
  let mut supportRows : Array Json := #[]
  let mut allRequiredFound := true
  for root in roots do
    let values := search env root
    let typesAndValues := search env root true
    for target in required do
      let path := values.path target
      let fallback := typesAndValues.path target
      allRequiredFound := allRequiredFound && path.isSome && (env.find? target).isSome
      rows := rows.push (Json.mkObj [
        ("root", Json.str root.toString),
        ("target", Json.str target.toString),
        ("present", toJson (env.find? target).isSome),
        ("valueProofPath", namePathJson path),
        ("valueProofEdges", pathEdgesJson env path),
        ("typeAndValuePath", namePathJson fallback),
        ("visitedValueProofConstants", toJson values.visited.size)])
    for target in supporting do
      supportRows := supportRows.push (Json.mkObj [
        ("root", Json.str root.toString),
        ("target", Json.str target.toString),
        ("present", toJson (env.find? target).isSome),
        ("valueProofPath", namePathJson (values.path target)),
        ("typeAndValuePath", namePathJson (typesAndValues.path target))])
  let report := Json.mkObj [
    ("status", Json.str (if allRequiredFound then "passed" else "missing-required-proof-path")),
    ("scope", Json.str "Actual constants in declaration values/proofs; type-only paths are separate. Import presence alone never passes a required target."),
    ("roots", Json.arr (roots.map fun n => Json.str n.toString)),
    ("requiredTargetsPerRoot", toJson required.size),
    ("requiredPaths", Json.arr rows),
    ("supportingProperties", Json.arr supportRows),
    ("supportingPropertyPolicy", Json.str "Canonicity and arbitrary-weight theorems are separately checked supporting properties. They need not occur in the unweighted counting proof. Their presence is reported without being counted as a proof dependency."),
    ("allRequiredValueProofPathsFound", toJson allRequiredFound)]
  liftIO <| IO.println ("MARKED_KERNEL_PATHS_JSON:" ++ report.compress)
  unless allRequiredFound do
    throwError "One or more required Main-to-retained-class proof-expression paths are absent; inspect the JSON report."
