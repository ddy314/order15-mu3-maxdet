import Det15.Results
import Det15.FanoFactorComplete
import Det15.BalancedWeighing
import Det15.GeneralEnergyGap
import Det15.CapacityReplay
import Det15.ColourBranch
import Det15.MatchingBranch
import Det15.TriangleNormalization
import Det15.ColourAssemblyReplay
import Det15.OrderFifteenReduction
import Det15.CapacityGraph
import Det15.ComplexClassification
import Det15.ThirteenExclusion
import Det15.FourteenSupport
import Det15.ResidualSupport
import Det15.OrderFifteen
import Lean.Util.CollectAxioms

open Lean Elab Command

private def auditedResults : List Name :=
  [``Det15.gram_intertwines, ``Det15.complex_roots_represented,
   ``Det15.gram_colour_arithmetic, ``Det15.energy_residues,
   ``Det15.high_energy_excluded, ``Det15.better_than_witness_mem_shells,
   ``Det15.componentLabels_count, ``Det15.componentLabels_norms,
   ``Det15.edgeComponent_det, ``Det15.largeDetEdgeLabels_count, ``Det15.largeDetEdgeLabels_norms,
   ``Det15.gram_label_mem, ``Det15.sorted_colour_frontier,
   ``Det15.row_isolate_excludes_column_leaf, ``Det15.no_hadamard_order15,
   ``Det15.triangle_block_sum_pattern, ``Det15.triangle_two_terms_nonzero, ``Det15.seven_edges_bound,
   ``Det15.energy_pos_order15, ``Det15.candidateShells_count,
   ``Det15.paperWitness_complex_attains, ``Det15.paperWitness_energy,
   ``Det15.attainingMatrices_attain, ``Det15.attainingMatrices_inequivalent]

private def auditedSearchResults : List Name :=
  [``Det15.exactDet_eq_det, ``Det15.exists_connected_order,
   ``Det15.det_le_principal_of_const_diag, ``Det15.gram_component_det_test,
   ``Det15.gram_component_weight_le, ``Det15.componentCatalogueWithBudget_complete_ordered,
   ``Det15.gram_component_in_budget_catalogue, ``Det15.gram_component_in_catalogue,
   ``Det15.edgeAlphabet_count, ``Det15.componentCatalogue_three_count,
   ``Det15.componentCatalogue_four_weight_five_count, ``Det15.energy_adjoint,
   ``Det15.energy_colour_cut, ``Det15.energy_at_least_42,
   ``Det15.remainingShells_count, ``Det15.better_than_witness_mem_remaining_shells,
   ``Det15.flat_frame_rank_bound, ``Det15.degree_mul_opposite_active_ge_order,
   ``Det15.hub_isolates_frame_bound, ``Det15.det_le_schur_diagonal, ``Det15.pure_pure_energy_at_least_72,
   ``Det15.no_orthogonal_fourteen_rows, ``Det15.energy_at_least_72,
   ``Det15.inverse_lower_of_upper, ``Det15.cross_quadratic_lower_of_upper, ``Det15.det_le_block_schur,
   ``Det15.posSemidef_of_scaled_eisenstein_factor, ``Det15.unit_edge_six_upper,
   ``Det15.rational_dual_excludes_nonnegative_solution, ``Det15.gram_defect_singular_of_opposite_isolate,
   ``Det15.mixed_component_order_le_six, ``Det15.componentCatalogue_weight_five_counts,
   ``Det15.small_energy_pure_or_single_minority, ``Det15.energy_mod_nine_zero_at_least_72,
   ``Det15.energy_at_least_60, ``Det15.refinedShells_values, ``Det15.refinedShells_count,
   ``Det15.better_than_witness_mem_refined_shells, ``Det15.mixed_component_in_weight_five_catalogue,
   ``Det15.same_colour_component_normalization, ``Det15.gram_component_order_le,
   ``Det15.componentCatalogue_five_weight_five_count, ``Det15.componentCatalogue_six_weight_five_count]

private def auditedBoundaryResults : List Name :=
  [``Det15.at_least_witness_mem_refined_shells, ``Det15.at_least_witness_mem_inclusive_shells,
   ``Det15.energy_seventytwo_excluded, ``Det15.at_least_witness_mem_shells_of_capacity_nine,
   ``Det15.mixed_energy_ne_87_of_capacity_nine, ``Det15.no_odd_two_norm,
   ``Det15.complex_upper_bound_iff,
   ``Det15.complex_attaining_iff, ``Det15.eigenvalue_dvd_squaredDet,
   ``Det15.gram_defect_nonsingular_of_attaining, ``Det15.no_row_isolate_of_attaining,
   ``Det15.gram_defect_charpoly_eq, ``Det15.block_kernel_finrank_le,
   ``Det15.no_equal_height_eigenvectors, ``Det15.spectral_rectangle_of_common_factor,
   ``Det15.gram_block_spectral_rectangle, ``Det15.internal_edge_of_largeDet_colour_fibre,
   ``Det15.spectrum_product_fourth_moment, ``Det15.det_le_of_fourth_moment, ``Det15.exp_neg_le_inv_taylor,
   ``Det15.bipartite_component_below_threshold, ``Det15.squaredDet_le_of_matchingHub,
   ``Det15.friendship_unique_hub_column, ``Det15.friendship_factor_paired,
   ``Det15.matching_attaining_monomial_friendship, ``Det15.det_le_two_hub_schur]

private def auditedCoverageResults : List Name :=
  [``Det15.OrthogonalCapacity.normalize_three, ``Det15.OrthogonalCapacity.witness_orthogonal,
   ``Det15.OrthogonalCapacity.excludesSeven_zero, ``Det15.OrthogonalCapacity.excludesSeven_of_candidateCheck,
   ``Det15.orthogonal_rows_card_le_nine_of_excludesSeven, ``Det15.energy_ge_cut_of_capacity,
   ``Det15.mixed_energy_of_capacity_nine, ``Det15.gram_component_det_test_inclusive,
   ``Det15.gram_component_in_budget_catalogue_inclusive,
   ``Det15.gram_component_in_quotient_catalogue, ``Det15.componentQuotientCatalogue_pairwise,
   ``Det15.componentBucketCatalogue_eq, ``Det15.ComponentEquivalent.charpoly_eq,
   ``Det15.exists_component_partition, ``Det15.det_eq_prod_componentBlocks,
   ``Det15.charpoly_blockDiagonal'_eq_prod]

#print axioms Det15.complex_upper_bound_iff
#print axioms Det15.friendship_factor_paired
#print axioms Det15.attainingMatrices_inequivalent

private def auditedStageResults : List Name :=
  [``Det15.attaining_105_single_minority, ``Det15.attaining_mixed_105_matching,
   ``Det15.matching_attaining_monomial_paired, ``Det15.attaining_105_paired,
   ``Det15.OrthogonalCapacity.no_orthogonal_ten_of_reducedCaseCheck,
   ``Det15.gram_component_in_unitTreeCatalogue,
   ``Det15.pure_energy_eightyone_isolate_free_partition,
   ``Det15.pure_energy_eightyone_isolate_free_defect_ne_zero,
   ``Det15.pure_energy_eightyone_column_isolate_free,
   ``Det15.fano_lines_normalize, ``Det15.FriendshipPairedFactor.exists_fano_paired_blocks,
   ``Det15.FanoPairedBlocks.mem_packed_search, ``Det15.friendship_factor_complete_of_packed,
   ``Det15.friendship_factor_complete, ``Det15.attaining_105_complete,
   ``Det15.weighing7_orth, ``Det15.zeroIncidence7_design,
   ``Det15.weighing25_orth_left, ``Det15.weighing25_orth_right,
   ``Det15.support25_balanced_left, ``Det15.support25_balanced_right, ``Det15.zeroIncidence25_design,
   ``Det15.exists_bh3, ``Det15.exists_bh6, ``Det15.complete_orthogonal_rows, ``Det15.energy_gap_no_butson,
   ``Det15.OrthogonalCapacity.reducedCaseCheck_four, ``Det15.OrthogonalCapacity.no_orthogonal_ten_of_reducedCases123,
   ``Det15.OrthogonalCapacity.orthogonal_rows_card_le_nine_of_reducedCases123,
   ``Det15.competitive_no_middle_colour_fibre, ``Det15.competitive_exists_large_colour_fibre,
   ``Det15.competitive_no_ten_colour_fibre, ``Det15.competitive_exists_colour_fibre_eleven,
   ``Det15.matching_gram_threshold, ``Det15.energy_eq_105_of_matching_gram, ``Det15.matching_branch_complete,
   ``Det15.single_minority_matching_complete, ``Det15.squaredDet_adjointExponents, ``Det15.global_order_fifteen_of_matching_coverage,
   ``Det15.TrianglePairSum.opposite_groups_inner_ne_zero, ``Det15.paired_fourier_block_obstruction,
   ``Det15.no_normalized_triangle_matching_gram, ``Det15.triangle_fourier_profile_of_sum_zero,
   ``Det15.triangle_matching_intertwiner, ``Det15.triangle_central_block_constant,
   ``Det15.no_canonical_triangle_matching_defects, ``Det15.no_signed_canonical_triangle_matching_defects,
   ``Det15.no_weighted_triangle_matching_defects, ``Det15.no_triangle_plus_six_pairs,
   ``Det15.weightedTriangle_det_of_charpoly, ``Det15.small_colour_frontier_assembly_bound,
   ``Det15.small_colour_assembly_excludes_threshold,
   ``Det15.competitive_no_small_majority_fibre, ``Det15.competitive_exists_colour_fibre_thirteen,
   ``Det15.competitive_colour_fibre_cases, ``Det15.competitive_pure_or_single_minority_both,
   ``Det15.majority_opposite_isolates_le_one_of_full_rank,
   ``Det15.BitsetClique.testBit_difference, ``Det15.BitsetClique.noClique_sound,
   ``Det15.OrthogonalCapacity.testBit_vertexMask,
   ``Det15.OrthogonalCapacity.CapacityBitset.Counts.read_increment,
   ``Det15.OrthogonalCapacity.CapacityBitset.read_count,
   ``Det15.OrthogonalCapacity.CapacityBitset.Counts.testBit_equalTo,
   ``Det15.OrthogonalCapacity.CapacityBitset.testBit_count_equalTo,
   ``Det15.OrthogonalCapacity.CapacityBitset.Counts.testBit_atLeast,
   ``Det15.OrthogonalCapacity.CapacityBitset.testBit_orthogonalMask,
   ``Det15.OrthogonalCapacity.CapacityBitset.testBit_scoreMask_of_le,
   ``Det15.OrthogonalCapacity.CapacityBitset.testBit_neighbourMask_of_permitted,
   ``Det15.OrthogonalCapacity.CapacityGraph.pool_eq,
   ``Det15.OrthogonalCapacity.CapacityGraph.checkVertex_of_chunk,
   ``Det15.OrthogonalCapacity.CapacityGraph.checkVertex_sound,
   ``Det15.OrthogonalCapacity.CapacityGraph.excludes_suffix,
   ``Det15.OrthogonalCapacity.no_orthogonal_ten_of_suffix_checks,
   ``Det15.competitive_colour_principal_bound_of_radii,
   ``Det15.competitive_colour_principal_bound,
   ``Det15.competitive_colour_thirteen_principal_ratio,
   ``Det15.competitive_colour_fourteen_principal_ratio,
   ``Det15.competitive_colour_minor_ratio, ``Det15.single_cross_lower,
   ``Det15.det_le_prefix_of_weighted_predecessors, ``Det15.det_le_of_weighted_predecessors,
   ``Det15.competitive_colour_forbids_predecessors_of_ratio,
   ``Det15.competitive_colour_thirteen_forbids_five_predecessors,
   ``Det15.competitive_colour_fourteen_forbids_eight_predecessors,
   ``Det15.competitive_thirteen_component_count, ``Det15.competitive_thirteen_complete_components,
   ``Det15.competitive_thirteen_edge_norm, ``Det15.triangle_le_of_modulus,
   ``Det15.competitive_no_thirteen_fibre_of_capacity_nine,
   ``Det15.competitive_colour_types_of_capacity_nine,
   ``Det15.competitive_fourteen_isolate_free_pairs, ``Det15.competitive_fourteen_isolate_free_complete,
   ``Det15.complex_monomial_iff, ``Det15.complex_attaining_classification_iff,
   ``Det15.complex_attainingMatrices_inequivalent,
   ``Det15.competitive_classified_or_residual_support,
   ``Det15.RectangleShape.exclude, ``Det15.coprime_of_integer_identity,
   ``Det15.spectralCases_obstructed, ``Det15.capacity_of_three_graphs,
   ``Det15.exclude_fourteen_isolates, ``Det15.no_opposite_isolate,
   ``Det15.pureProfile_compatible, ``Det15.exclude_pure_profiles, ``Det15.exclude_pure_census,
   ``Det15.competitive_of_censuses, ``Det15.order_fifteen_of_censuses]

#print axioms Det15.attaining_105_paired

run_cmd do
  let results := auditedResults ++ auditedSearchResults ++ auditedBoundaryResults ++
    auditedCoverageResults ++ auditedStageResults
  for result in results do
    let axioms ← collectAxioms result
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {result}"
    logInfo m!"{result}: {axioms.toList}"
  logInfo m!"Audited {results.length} declarations."
