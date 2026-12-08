import WindowMomentCertificate
namespace FourthKernel.Moments
open Finset PrimeFourthUniversal.Cross PrimeFourthWindows PrimeFourthWide
theorem full_window {x n E:ℕ} (size:x<2^n) (fit:n≤2^E) (cap:n<4294967295) (pop:ones n x=n):
    weightedPopulation E n x=n*(n-1)/2:=by
  have sub:x.bitIndices.toFinset⊆range n:=by
    intro i hi
    apply mem_range.mpr
    by_contra! high
    exact (not_le_of_gt size) ((Nat.pow_le_pow_right (by decide : 0<2) high).trans
      (Nat.ge_two_pow_of_testBit (Nat.mem_bitIndices.mp (List.mem_toFinset.mp hi))))
  have card:x.bitIndices.toFinset.card=n:=by
    rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup,←ones_eq n x size cap,pop]
  have all_:x.bitIndices.toFinset=range n:=Finset.eq_of_subset_of_card_le sub (by simp [card])
  rw [weighted_population_eq size fit cap,all_]
  have eq:=sum_range_id_mul_two n
  omega

theorem saturated_window {x off n E:ℕ} (fit:n≤2^E) (cap:n<4294967295) (pop:populationAt x off n=n):
    windowMoment E x off n=off*n+n*(n-1)/2:=by
  unfold windowMoment
  rw [pop];exact congrArg (fun t=>off*n+t) (full_window (x:=clippedAt x off n) (cap_fit _ _) fit cap pop)

theorem final_window_pop {x a b c d p q r total:ℕ} (cap:a+b+c+d<4294967295)
    (size:populationAt x 0 (a+b+c+d)=total)
    (h1:populationAt x 0 a=p) (h2:populationAt x a b=q) (h3:populationAt x (a+b) c=r):
    populationAt x (a+b+c) d=total-(p+q+r):=by
  rw [population_split x 0 a (b+c+d) (a+b+c+d) a (by omega) (by omega) cap,
    population_split x a b (c+d) (b+c+d) (a+b) (by omega) rfl (by omega),
    population_split x (a+b) c d (c+d) (a+b+c) rfl rfl (by omega),h1,h2,h3] at size
  omega
end FourthKernel.Moments

