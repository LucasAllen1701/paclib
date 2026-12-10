import CaseStudies.EuclidEuler.Original
import CaseStudies.EuclidEuler.Clean

/-! The cleaned-up proofs prove the same statements as the originals. Each `example` holds by
`rfl` because the two theorems' types are the same (proofs of the same proposition are equal). -/

example : @Euclid = @EuclidEulerClean.Euclid := rfl
example : @Euler = @EuclidEulerClean.Euler := rfl
example : @Euclid_Euler = @EuclidEulerClean.Euclid_Euler := rfl
example : @perfect_definition = @EuclidEulerClean.perfect_definition := rfl
example : @coprime_dvd_padicValNat = @EuclidEulerClean.coprime_dvd_padicValNat := rfl
example : @sum_of_non_zero_eq_zero_imp_empty =
    @EuclidEulerClean.sum_of_non_zero_eq_zero_imp_empty := rfl
example : @sum_of_subset_eq_set_imp_lsubset_eq_set =
    @EuclidEulerClean.sum_of_subset_eq_set_imp_lsubset_eq_set := rfl
example : @divisors_eq_pair_iff_prime = @EuclidEulerClean.divisors_eq_pair_iff_prime := rfl
