import Mathlib

/-
- Example: when creating a list, probably want a lemma about the length.
  - But e.g. filter might say the length is ≤, but this is not necessarily the shape of lemma we want for other things.
  - But we still want *some* lemma. Question: given some type (e.g. `List`), across different definitions on `List`, are there common definitions involved in theorems about them (measure)
    - What counts as noise? Seems like maybe `::` and `map` are not noisy interactions.
  - More general: way to *phrase* missions for API hole scouting + requirements
-/

-- def
/-
1. Get all functions acting on Lists (TODO: generalize and/or refine)
2. Form links `f ↔ g` when they're mentioned in the same theorem
-/

open Lean

def Lean.Expr.isAPIOf (n : Name) : Expr → Bool
  | .forallE _ btype body _ =>
    btype.isAppOf' n || Lean.Expr.isAPIOf n body
  | .mdata _ a => Lean.Expr.isAPIOf n a
  | e => e.isAppOf' n

run_meta
  let { type .. } ← getConstVal ``List.length
  logInfo m!"{type.isAPIOf ``List}"

#check wasOriginallyTheorem

-- structure Neighbor where

-- Note: oops! checks isInstanceReducible
run_meta do
  let { type .. } ← getConstVal ``List.length_map
  let listConsts ← type.foldRelevantConstants (init := #[])
    fun name acc => return acc.push name
  logInfo m!"{listConsts}"


#do_meta
  let env ← getEnv
  let mut s : Std.HashMap Name NameSet := {} -- TODO: collect theorems
  -- if true then return
  for (name, info) in env.constants.map₁ do
    if name.hasMacroScopes then continue
    if name.isInternalDetail then continue
    if isReservedName env name then continue
    if env.isPrivateOrAutoDecl name then continue
    if info.isUnsafe then continue
    if Linter.isDeprecated env name then continue
    if !wasOriginallyTheorem env name then
      if info.type.isAPIOf ``List then
        s := s.insert name {}
  for (name, info) in env.constants.map₁ do
    if name.hasMacroScopes then continue
    if name.isInternalDetail then continue
    if isReservedName env name then continue
    if env.isPrivateOrAutoDecl name then continue
    if info.isUnsafe then continue
    if Linter.isDeprecated env name then continue
    if wasOriginallyTheorem env name then
      let listConsts := info.type.foldConsts (init := #[])
        fun name acc => if s.contains name then acc.push name else acc
      for h : i in 0...listConsts.size do
        for h : j in i<...listConsts.size do
          s := s.alter listConsts[i] fun arr? => arr?.get!.insert listConsts[j]
          s := s.alter listConsts[j] fun arr? => arr?.get!.insert listConsts[i]


example : True := trivial

instance : ToMessageData NameSet where
  toMessageData s := m!"{s.toArray}"

#do_meta
  -- if true then return
  let sa := s.toArray.qsort (·.2.size > ·.2.size)
  let skeys := sa.map fun (key, vals) => (key, vals.size)
  logInfo m!"{skeys.take 10}"
  logInfo m!"{skeys.findIdx? (·.1 == ``List.length)}"
  -- logInfo m!"{s[``List.length]!}"
  let saNoLength := sa.filter fun (key, vals) =>
    !vals.contains ``List.length && !(`Std.Internal).isPrefixOf key
  let skeysNoLength := saNoLength.map fun (key, vals) => (key, vals.size)
  logInfo m!"Without length:\n\n{skeysNoLength.take 10}"

open ImportGraph Diff

instance : VennLike NameSet where
  sdiff := (· \ ·)
  inter := (· ∩ ·)
  isEmpty := (·.isEmpty)

instance : Diff.Measurable NameSet where
  measure := (·.size)


-- TODO: Good to separate results by specialization of parameters in the API in question
-- E.g. if a theorem just involves `List Unit`, maybe it doesn't matter

-- TODO: separate by whether we return a list, take in a list as a hyp, or both
-- TODO: what about taking in two lists? Take in `(f : List α → _)` or `(f : _ → List α)` as a hypothesis without either of the others?
-- Collect different "API patterns/shapes" in terms of where the `List` appears in the API?

-- Create a "lemma package" or "shape" ensuring that all lemmas for a definition of a certain "kind" exist, e.g. we have all the `get?` lemmas when we
-- e.g. `maxKey?`, `maxKey!`, etc.; `get?` `get!` `getD`; basically every definition that can "optionally return something" gets a full punctuation/suffix suite. Should all of those exist, or should we insist we just use somehow?

-- `@[option_defs] def a? : Option _`; actually, on the `isSome` lemma

#check Std.HashMap.isSome_getElem?_iff_mem
#check Std.TreeMap.isSome_minKey?_modify_eq_isSome
#check Std.TreeMap.maxKey?
#check Std.TreeMap.isSome_maxKey?_iff_isEmpty_eq_false
#check Std.TreeMap.maxKey

#check List.map_permutationsAux2
#check List.toArray_drop

#check Array.toList_drop

open ImportGraph Diff
#do_meta
  let t : Transition NameSet := { initial := s[``Array.toList]!, final := s[``List.toArray]! }
  let v := t.toVenn
  let table : Array (Table.Row 5) := #[Venn.header, v.toRow "avl"]
  logInfo m!"{Table.formatSimple table}"
  logInfo m!"List.toArray has exclusively:\n{v.plus}"
  logInfo m!"Array.toList has:\n{v.minus}"
  -- Question: corresponding lemmas across translation?
