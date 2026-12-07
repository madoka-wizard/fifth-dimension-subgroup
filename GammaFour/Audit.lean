import GammaFour.Main
import Tahara.AuditSupport

#check GammaFour.dimension_five_le_gamma_four_finite
#check GammaFour.tahara_D5_mem_gamma_four
#check GammaFour.finite_pGroup_coordinates
#check GammaFour.admissible_word_eq_one

#print axioms GammaFour.alternating_integer_lift
#print axioms GammaFour.liftWitness_exists
#print axioms GammaFour.evenLiftWitness_exists
#print axioms GammaFour.finite_pGroup_coordinates
#print axioms GammaFour.word_as_triple_product
#print axioms GammaFour.word_eq_one_of_triple_corrections
#print axioms GammaFour.admissible_word_eq_one
#print axioms GammaFour.dimension_five_eq_bot_of_primary
#print axioms GammaFour.dimension_five_le_gamma_four_finite

run_cmd Tahara.assertStandardAxioms #[``GammaFour.augmentationPower_map,
      ``GammaFour.gamma_quotient_eq_bot,
      ``GammaFour.word_normalized,
      ``GammaFour.integerDiagonalization_exists,
      ``GammaFour.alternating_integer_lift,
      ``GammaFour.liftWitness_exists,
      ``GammaFour.AdmissibleVector.correct,
      ``GammaFour.symmetric_elimination,
      ``GammaFour.evenLiftWitness_exists,
      ``GammaFour.finite_pGroup_coordinates,
      ``GammaFour.word_as_triple_product,
      ``GammaFour.word_eq_one_of_triple_corrections,
      ``GammaFour.admissible_word_eq_one,
      ``GammaFour.dimension_five_eq_bot_of_primary,
      ``GammaFour.dimension_five_le_gamma_four_finite]
