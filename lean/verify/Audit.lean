import RothschildBalance

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true

#check RothschildBalance.local_moves
#print axioms RothschildBalance.local_moves
#check RothschildBalance.discrete_shape
#print axioms RothschildBalance.discrete_shape
#check RothschildBalance.integer_optimum
#print axioms RothschildBalance.integer_optimum
#check RothschildBalance.score_normalization
#print axioms RothschildBalance.score_normalization
#check RothschildBalance.turan_count
#print axioms RothschildBalance.turan_count
#check RothschildBalance.fixed_pattern_limit
#print axioms RothschildBalance.fixed_pattern_limit
#check RothschildBalance.residue_asymptotics
#print axioms RothschildBalance.residue_asymptotics
#check RB.starColouring_count
#print axioms RB.starColouring_count
#check RB.multipartite_star_count
#print axioms RB.multipartite_star_count
#check RB.multipartite_star_valid
#print axioms RB.multipartite_star_valid
#check RB.maximal_isClique_iff_one_per_part
#print axioms RB.maximal_isClique_iff_one_per_part
#check RB.card_maximal_cliques
#print axioms RB.card_maximal_cliques
#check RothschildBalance.model_cliques
#print axioms RothschildBalance.model_cliques
#check RothschildBalance.graph_lower_bound
#print axioms RothschildBalance.graph_lower_bound
#check RothschildBalance.stability_interface
#print axioms RothschildBalance.stability_interface

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `RothschildBalance || mod.toString.startsWith "RB" do continue
    count := count + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  for ax in allowed do
    unless found.contains ax do throwError "Expected dependency missing {ax}"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in #[``RothschildBalance.local_moves, ``RothschildBalance.discrete_shape,
      ``RothschildBalance.integer_optimum, ``RothschildBalance.score_normalization,
      ``RothschildBalance.turan_count, ``RothschildBalance.fixed_pattern_limit,
      ``RothschildBalance.residue_asymptotics, ``RB.starColouring_count,
      ``RB.multipartite_star_count, ``RB.multipartite_star_valid,
      ``RB.maximal_isClique_iff_one_per_part, ``RB.card_maximal_cliques,
      ``RothschildBalance.model_cliques, ``RothschildBalance.graph_lower_bound,
      ``RothschildBalance.stability_interface] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants) {used.toList}"
