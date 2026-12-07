import Tahara.Main
import Tahara.AuditSupport

/-! ## Algebra and augmentation filtration -/

#print axioms Tahara.AugPow_one_eq_ker_augmentation
#print axioms Tahara.AugPow_succ_le
#print axioms Tahara.gamma_commutator_le
#print axioms Tahara.commR_zpow_left_of_mem_gamma2
#print axioms Tahara.delta_commR
#print axioms Tahara.delta_interchange
#print axioms Tahara.delta_gamma_mem
#print axioms Tahara.theta3
#print axioms Tahara.theta3_eq_zero_iff

/-! ## Certificates, collection, and integral bases -/
#print axioms Tahara.Certificate.eval_product
#print axioms Tahara.Certificate.map_eval_eq_zero
#print axioms Tahara.exponentLT_wellFounded
#print axioms Tahara.exponentLT_of_first_changed
#print axioms Tahara.fullPower_eq
#print axioms Tahara.delta_pow_eq_power_delta_sub_lower
#print axioms Tahara.delta_pow_eq_power_delta_sub_certificate
#print axioms Tahara.CyclicCoordinates.normalFormEquiv
#print axioms Tahara.CyclicCoordinates.forwardNormalFormEquiv
#print axioms Tahara.gammaFourCoordinates_nonempty
#print axioms Tahara.GammaFourCoordinates.generatorWord_eq_eval
#print axioms Tahara.CyclicCoordinates.basicGroupWordEquiv
#print axioms Tahara.CyclicCoordinates.basicProduct_mem_AugPow
#print axioms Tahara.pascal_one_coordinate_inverse
#print axioms Tahara.pascal_one_coordinate_inverse_reverse
#print axioms Tahara.pascal_box_inverse
#print axioms Tahara.pascal_box_inverse_reverse
#print axioms Tahara.finOrderedProduct_sum
#print axioms Tahara.finOrderedProduct_one_add_pow
#print axioms Tahara.finOrderedProduct_pow_one_add
#print axioms Tahara.CyclicCoordinates.groupBasisElement_expand
#print axioms Tahara.CyclicCoordinates.basicProduct_expand
#print axioms Tahara.CyclicCoordinates.basicPascal_inverse_reverse
#print axioms Tahara.CyclicCoordinates.basicProductLinearEquiv
#print axioms Tahara.CyclicCoordinates.basicProductBasis
#print axioms Tahara.CyclicCoordinates.augmentation_eq_basicProductBasis_repr_zero
#print axioms Tahara.CyclicCoordinates.basicProductBasis_repr_x_full_at_xLinear
#print axioms Tahara.CyclicCoordinates.basicProductBasis_repr_x_full_at_xSquare
#print axioms Tahara.CyclicCoordinates.basicProductBasis_repr_x_full_at_yLinear
#print axioms Tahara.CyclicCoordinates.basicProductBasis_repr_y_full_at_yLinear
#print axioms Tahara.CyclicCoordinates.basicProductBasis_repr_scaled_square_two_at_xLinear
#print axioms Tahara.CyclicCoordinates.basicProductBasis_repr_scaled_pair_at_pair
#print axioms Tahara.CyclicCoordinates.i3GeneratorValue_mem
#print axioms Tahara.CyclicCoordinates.x_power_eq_structure_mul_remainder
#print axioms Tahara.CollectionCall.wellFounded
#print axioms Tahara.CollectionCall.locate_first_active
#print axioms Tahara.CollectionCall.located_letter_gt
#print axioms Tahara.CollectionCall.swapped
#print axioms Tahara.CollectionCall.drop_to_correction
#print axioms Tahara.CollectionCall.drop_after_i
#print axioms Tahara.CollectionCall.retain_with_correction
#print axioms Tahara.CollectionCall.retain_i_with_correction
#print axioms Tahara.CollectionCall.leading_suffix
#print axioms Tahara.eval_interchangeCert
#print axioms Tahara.minWeight_interchangeCert
#print axioms Tahara.exists_activeCollection
#print axioms Tahara.exists_orderedCollection
#print axioms Tahara.CyclicCoordinates.eval_collectionCorrection
#print axioms Tahara.CyclicCoordinates.exists_cyclicOrderedCollection
#print axioms Tahara.CyclicCoordinates.orderedWeightedSpan_eq_AugPow
#print axioms Tahara.CyclicCoordinates.eval_fullPowerReplacement

/-! ## Arithmetic admissibility and final presentation -/

#print axioms Tahara.AdmissibleExplicit.neg
#print axioms Tahara.AdmissibleExplicit.add
#print axioms Tahara.CyclicCoordinates.ker_Phi_eq_relationSubmodule
#print axioms Tahara.CyclicCoordinates.admissibleExplicit_iff_visibleCoordinatesZero
#print axioms Tahara.CyclicCoordinates.recoveryHom_canonicalCoordinate
#print axioms Tahara.CyclicCoordinates.recoveryHom_relationCombination
#print axioms Tahara.CyclicCoordinates.mem_gamma_three_of_mem_D5
#print axioms Tahara.CyclicCoordinates.canonicalCoordinate_mem_relationSubmodule_of_mem_D5
#print axioms Tahara.CyclicCoordinates.admissible_relation_representation_of_mem_D5
#print axioms Tahara.CyclicCoordinates.fixedBaseWord_inverse_eq_of_relationCombination_eq_canonical
#print axioms Tahara.CyclicCoordinates.fixedBaseWord_inverse_mem_D5_of_admissible
#print axioms Tahara.CyclicCoordinates.exists_admissible_taharaWord_of_mem_D5
#print axioms Tahara.CyclicCoordinates.taharaWord_mem_D5_of_admissible
#print axioms Tahara.tahara_theorem

run_cmd Tahara.assertStandardAxioms #[``Tahara.tahara_theorem,
  ``Tahara.CyclicCoordinates.ker_Phi_eq_relationSubmodule,
  ``Tahara.CyclicCoordinates.i3Basis]
