import Lean

/-! Read-only expression dependency search. No GinibreProducts import here. -/

open Lean

namespace MarkedKernelPaths

def projectName (name : Name) : Bool :=
  let text := name.toString
  text.startsWith "GinibreProducts." || text.startsWith "_private.GinibreProducts."

def valueDependencies (info : ConstantInfo) : Array Name :=
  match info.value? (allowOpaque := true) with
  | some value => value.getUsedConstants.filter projectName
  | none => #[]

def expressionDependencies (info : ConstantInfo) (includeDeclarationType : Bool) : Array Name :=
  if includeDeclarationType then
    info.getUsedConstantsAsSet.toArray.filter projectName
  else
    valueDependencies info

structure SearchTree where
  root : Name
  parents : Std.HashMap Name Name
  visited : NameSet
  valueMode : Bool

/-- One breadth-first search per root, with no import-graph edges. -/
def search (env : Environment) (root : Name) (includeDeclarationType := false) : SearchTree := Id.run do
  let mut queue : Array Name := #[root]
  let mut index : Nat := 0
  let mut parents : Std.HashMap Name Name := {}
  let mut visited : NameSet := ({} : NameSet).insert root
  while index < queue.size do
    let name := queue[index]!
    index := index + 1
    if let some info := env.find? name then
      for child in expressionDependencies info includeDeclarationType do
        if !visited.contains child then
          visited := visited.insert child
          parents := parents.insert child name
          queue := queue.push child
  return { root, parents, visited, valueMode := !includeDeclarationType }

def SearchTree.path (tree : SearchTree) (target : Name) : Option (Array Name) := Id.run do
  if !tree.visited.contains target then return none
  let mut path := #[target]
  let mut cursor := target
  let mut fuel := tree.visited.size + 1
  while cursor != tree.root do
    if fuel == 0 then return none
    fuel := fuel - 1
    let some parent := tree.parents[cursor]? | return none
    path := #[parent] ++ path
    cursor := parent
  return some path

def namePathJson (path : Option (Array Name)) : Json :=
  match path with
  | some names => Json.arr (names.map fun name => Json.str name.toString)
  | none => Json.null

def pathEdgesJson (env : Environment) (path : Option (Array Name)) : Json := Id.run do
  let some names := path | return Json.arr #[]
  let mut edges : Array Json := #[]
  for i in [:names.size - 1] do
    let parent := names[i]!
    let child := names[i + 1]!
    let inValue := match env.find? parent with
      | some info => (valueDependencies info).contains child
      | none => false
    edges := edges.push (Json.mkObj [
      ("from", Json.str parent.toString),
      ("to", Json.str child.toString),
      ("occurrence", Json.str (if inValue then "value/proof expression" else "declaration type or inductive metadata"))])
  return Json.arr edges

end MarkedKernelPaths
