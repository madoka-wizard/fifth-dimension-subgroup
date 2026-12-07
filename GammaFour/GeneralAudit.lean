import GammaFour.MainResults
import Tahara.AuditSupport

#check @GammaFour.dimension_five_le_gamma_four
#check @GammaFour.dimension_five_le_gamma_four_of_finite
#check @GammaFour.tahara_D5_mem_gamma_four_all
#check @GammaFour.exists_finitely_generated_dimension_witness
#check @GammaFour.FiniteApproximation.nilpotent_separated



#print axioms GammaFour.FiniteApproximation.finite_character
#print axioms GammaFour.FiniteApproximation.last_layer_fg
#print axioms GammaFour.FiniteApproximation.nilpotent_separated
#print axioms GammaFour.exists_finitely_generated_dimension_witness
#print axioms GammaFour.dimension_five_le_gamma_four
#print axioms GammaFour.dimension_five_expanded

run_cmd Tahara.assertStandardAxioms #[``GammaFour.FiniteApproximation.nilpotent_separated,
      ``GammaFour.exists_finitely_generated_dimension_witness,
      ``GammaFour.dimension_five_le_gamma_four,
      ``GammaFour.dimension_five_le_gamma_four_of_finite,
      ``GammaFour.tahara_D5_mem_gamma_four_all,
      ``GammaFour.dimension_five_expanded]
