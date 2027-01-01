module
import all OsculatingCongruences.Rate
import all OsculatingCongruences.RateEntropy
import all OsculatingCongruences.RateHook
import all OsculatingCongruences.RateRound

#check OsculatingCongruences.Jet.Rate.entropy
#print OsculatingCongruences.Jet.Rate.entropy
#print axioms OsculatingCongruences.Jet.Rate.entropy
#check OsculatingCongruences.Jet.Rate.weight
#print OsculatingCongruences.Jet.Rate.weight
#print axioms OsculatingCongruences.Jet.Rate.weight
#check OsculatingCongruences.Jet.Rate.normalizer
#print OsculatingCongruences.Jet.Rate.normalizer
#print axioms OsculatingCongruences.Jet.Rate.normalizer
#check OsculatingCongruences.Jet.Rate.tilt
#print OsculatingCongruences.Jet.Rate.tilt
#print axioms OsculatingCongruences.Jet.Rate.tilt
#check OsculatingCongruences.Jet.Rate.weight_nonneg
#print OsculatingCongruences.Jet.Rate.weight_nonneg
#print axioms OsculatingCongruences.Jet.Rate.weight_nonneg
#check OsculatingCongruences.Jet.Rate.normalizer_pos
#print OsculatingCongruences.Jet.Rate.normalizer_pos
#print axioms OsculatingCongruences.Jet.Rate.normalizer_pos
#check OsculatingCongruences.Jet.Rate.tilt_pos
#print OsculatingCongruences.Jet.Rate.tilt_pos
#print axioms OsculatingCongruences.Jet.Rate.tilt_pos
#check OsculatingCongruences.Jet.Rate.tilt_sum
#print OsculatingCongruences.Jet.Rate.tilt_sum
#print axioms OsculatingCongruences.Jet.Rate.tilt_sum
#check OsculatingCongruences.Jet.Rate.tilt_anti
#print OsculatingCongruences.Jet.Rate.tilt_anti
#print axioms OsculatingCongruences.Jet.Rate.tilt_anti
#check OsculatingCongruences.Jet.Rate.tilt_left
#print OsculatingCongruences.Jet.Rate.tilt_left
#print axioms OsculatingCongruences.Jet.Rate.tilt_left
#check OsculatingCongruences.Jet.Rate.tilt_right
#print OsculatingCongruences.Jet.Rate.tilt_right
#print axioms OsculatingCongruences.Jet.Rate.tilt_right
#check OsculatingCongruences.Jet.Rate.tilt_middle
#print OsculatingCongruences.Jet.Rate.tilt_middle
#print axioms OsculatingCongruences.Jet.Rate.tilt_middle
#check OsculatingCongruences.Jet.Rate.tilt_continuous
#print OsculatingCongruences.Jet.Rate.tilt_continuous
#print axioms OsculatingCongruences.Jet.Rate.tilt_continuous
#check OsculatingCongruences.Jet.Rate.entropy_continuous
#print OsculatingCongruences.Jet.Rate.entropy_continuous
#print axioms OsculatingCongruences.Jet.Rate.entropy_continuous
#check OsculatingCongruences.Jet.Rate.entropy_zero
#print OsculatingCongruences.Jet.Rate.entropy_zero
#print axioms OsculatingCongruences.Jet.Rate.entropy_zero
#check OsculatingCongruences.Jet.Rate.entropy_one
#print OsculatingCongruences.Jet.Rate.entropy_one
#print axioms OsculatingCongruences.Jet.Rate.entropy_one
#check OsculatingCongruences.Jet.Rate.boundary
#print OsculatingCongruences.Jet.Rate.boundary
#print axioms OsculatingCongruences.Jet.Rate.boundary
#check OsculatingCongruences.Jet.Rate.tangent_strict
#print OsculatingCongruences.Jet.Rate.tangent_strict
#print axioms OsculatingCongruences.Jet.Rate.tangent_strict
#check OsculatingCongruences.Jet.Rate.entropy_strict
#print OsculatingCongruences.Jet.Rate.entropy_strict
#print axioms OsculatingCongruences.Jet.Rate.entropy_strict
#check OsculatingCongruences.Jet.Rate.cross_entropy
#print OsculatingCongruences.Jet.Rate.cross_entropy
#print axioms OsculatingCongruences.Jet.Rate.cross_entropy
#check OsculatingCongruences.Jet.Rate.unique_profile
#print OsculatingCongruences.Jet.Rate.unique_profile
#print axioms OsculatingCongruences.Jet.Rate.unique_profile
#check OsculatingCongruences.Jet.Rate.offset
#print OsculatingCongruences.Jet.Rate.offset
#print axioms OsculatingCongruences.Jet.Rate.offset
#check OsculatingCongruences.Jet.Rate.FullSize
#print OsculatingCongruences.Jet.Rate.FullSize
#print axioms OsculatingCongruences.Jet.Rate.FullSize
#check OsculatingCongruences.Jet.Rate.score
#print OsculatingCongruences.Jet.Rate.score
#print axioms OsculatingCongruences.Jet.Rate.score
#check OsculatingCongruences.Jet.Rate.Optimal
#print OsculatingCongruences.Jet.Rate.Optimal
#print axioms OsculatingCongruences.Jet.Rate.Optimal
#check OsculatingCongruences.Jet.Rate.FullSize.le
#print OsculatingCongruences.Jet.Rate.FullSize.le
#print axioms OsculatingCongruences.Jet.Rate.FullSize.le
#check OsculatingCongruences.Jet.Rate.errorTerm
#print OsculatingCongruences.Jet.Rate.errorTerm
#print axioms OsculatingCongruences.Jet.Rate.errorTerm
#check OsculatingCongruences.Jet.Rate.error_bound
#print OsculatingCongruences.Jet.Rate.error_bound
#print axioms OsculatingCongruences.Jet.Rate.error_bound
#check OsculatingCongruences.Jet.Rate.centered
#print OsculatingCongruences.Jet.Rate.centered
#print axioms OsculatingCongruences.Jet.Rate.centered
#check OsculatingCongruences.Jet.Rate.centered_eq
#print OsculatingCongruences.Jet.Rate.centered_eq
#print axioms OsculatingCongruences.Jet.Rate.centered_eq
#check OsculatingCongruences.Jet.Rate.log_offset
#print OsculatingCongruences.Jet.Rate.log_offset
#print axioms OsculatingCongruences.Jet.Rate.log_offset
#check OsculatingCongruences.Jet.Rate.error_limit
#print OsculatingCongruences.Jet.Rate.error_limit
#print axioms OsculatingCongruences.Jet.Rate.error_limit
#check OsculatingCongruences.Jet.Rate.centered_limit
#print OsculatingCongruences.Jet.Rate.centered_limit
#print axioms OsculatingCongruences.Jet.Rate.centered_limit
#check OsculatingCongruences.Jet.Rate.log_gap_limit
#print OsculatingCongruences.Jet.Rate.log_gap_limit
#print axioms OsculatingCongruences.Jet.Rate.log_gap_limit
#check OsculatingCongruences.Jet.Rate.score_eq
#print OsculatingCongruences.Jet.Rate.score_eq
#print axioms OsculatingCongruences.Jet.Rate.score_eq
#check OsculatingCongruences.Jet.Rate.normalized_sum
#print OsculatingCongruences.Jet.Rate.normalized_sum
#print axioms OsculatingCongruences.Jet.Rate.normalized_sum
#check OsculatingCongruences.Jet.Rate.score_limit
#print OsculatingCongruences.Jet.Rate.score_limit
#print axioms OsculatingCongruences.Jet.Rate.score_limit
#check OsculatingCongruences.Jet.Rate.rowFloor
#print OsculatingCongruences.Jet.Rate.rowFloor
#print axioms OsculatingCongruences.Jet.Rate.rowFloor
#check OsculatingCongruences.Jet.Rate.rounded
#print OsculatingCongruences.Jet.Rate.rounded
#print axioms OsculatingCongruences.Jet.Rate.rounded
#check OsculatingCongruences.Jet.Rate.floor_total
#print OsculatingCongruences.Jet.Rate.floor_total
#print axioms OsculatingCongruences.Jet.Rate.floor_total
#check OsculatingCongruences.Jet.Rate.rounded_full
#print OsculatingCongruences.Jet.Rate.rounded_full
#print axioms OsculatingCongruences.Jet.Rate.rounded_full
#check OsculatingCongruences.Jet.Rate.rounded_limit
#print OsculatingCongruences.Jet.Rate.rounded_limit
#print axioms OsculatingCongruences.Jet.Rate.rounded_limit
#check OsculatingCongruences.Jet.Rate.rounded_above
#print OsculatingCongruences.Jet.Rate.rounded_above
#print axioms OsculatingCongruences.Jet.Rate.rounded_above
#check OsculatingCongruences.Jet.Rate.rounded_comparison
#print OsculatingCongruences.Jet.Rate.rounded_comparison
#print axioms OsculatingCongruences.Jet.Rate.rounded_comparison
#check OsculatingCongruences.Jet.Rate.finite_rows
#print OsculatingCongruences.Jet.Rate.finite_rows
#print axioms OsculatingCongruences.Jet.Rate.finite_rows
#check OsculatingCongruences.Jet.Rate.best_at_size
#print OsculatingCongruences.Jet.Rate.best_at_size
#print axioms OsculatingCongruences.Jet.Rate.best_at_size
#check OsculatingCongruences.Jet.Rate.exists_optimal
#print OsculatingCongruences.Jet.Rate.exists_optimal
#print axioms OsculatingCongruences.Jet.Rate.exists_optimal
#check OsculatingCongruences.Jet.Rate.endpoints
#print OsculatingCongruences.Jet.Rate.endpoints
#print axioms OsculatingCongruences.Jet.Rate.endpoints
#check OsculatingCongruences.Jet.Rate.width_at_limit
#print OsculatingCongruences.Jet.Rate.width_at_limit
#print axioms OsculatingCongruences.Jet.Rate.width_at_limit
#check OsculatingCongruences.Jet.Rate.normalized_bounded
#print OsculatingCongruences.Jet.Rate.normalized_bounded
#print axioms OsculatingCongruences.Jet.Rate.normalized_bounded
#check OsculatingCongruences.Jet.Rate.tilt_limit
#print OsculatingCongruences.Jet.Rate.tilt_limit
#print axioms OsculatingCongruences.Jet.Rate.tilt_limit
#check OsculatingCongruences.Jet.Rate.profile
#print OsculatingCongruences.Jet.Rate.profile
#print axioms OsculatingCongruences.Jet.Rate.profile
