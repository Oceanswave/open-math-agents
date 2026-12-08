import PriorBoundary
namespace FourthKernel.Tail
open Finset OMA.S_oeis_a121571 A121571H1

theorem card_cap {T : Finset ℕ} (pr : ∀ p ∈ T, 7≤p ∧ p.Prime)
    (total : ∑ p ∈ T,p^4 ≤ 340250525752) : T.card ≤ 75 := by
  classical
  let low := (Finset.Icc 7 401).filter Nat.Prime
  have subset : T.filter (· ≤ 401) ⊆ low := by
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(pr i hi).1,le⟩,(pr i hi).2⟩
  have deficit : ∑ p ∈ T, (401^4 - p^4) ≤ ∑ p ∈ low, (401^4-p^4) := by
    rw [← Finset.sum_filter_add_sum_filter_not T (·≤401) (fun p : ℕ => 401^4-p^4)]
    have z : ∑ p ∈ T.filter (fun a => ¬a≤401), (401^4-p^4)=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hi' := (mem_filter.mp hi).2
      have bound : 401 ≤ i := by omega
      exact Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left bound 4)
    rw [z,add_zero]
    exact sum_le_sum_of_subset subset
  have val : ∑ p ∈ low, (401^4-p^4) = 1604296996800 := by decide +kernel
  have offset : T.card * 401^4 ≤ (∑ p ∈ T,p^4) + (∑ p ∈ T,(401^4-p^4)) := by
    rw [← sum_add_distrib, ← Nat.nsmul_eq_mul, ← sum_const]
    exact sum_le_sum (fun i hi => by omega)
  omega


private theorem sum_shape {s:Finset ℕ} (pr:∀ p∈s,p.Prime) {n:ℕ} (sum:n=∑ p∈s,p^4) (cap:n≤340250525752):
    ∃ k u:ℕ,k≤75 ∧ n=240*u+k+(if 2∈s then 16 else 0)+(if 3∈s then 81 else 0)+(if 5∈s then 625 else 0):=by
  let t:=s \ small
  have good:∀ p∈t,p.Prime ∧ 5<p:=by
    intro p hp
    obtain ⟨mem,out⟩:=mem_sdiff.mp hp
    exact ⟨pr p mem,special_prime_gt_five (pr p mem) out⟩
  have eq:total (s∩small)+total t=n:=sum ▸ sum_inter_add_sum_sdiff s small (fun p=>p^4)
  have ge (p:ℕ) (hp:p∈t):7≤p:=by
    have gt:=(good p hp).2
    have prime:=(good p hp).1
    have no:p≠6:=by rintro rfl;exact (by decide : ¬Nat.Prime 6) prime
    omega
  have bound:=card_cap (T:=t) (fun p hp=>⟨ge p hp,(good p hp).1⟩)
    (show ∑ p∈t,p^4≤340250525752 by change total t≤_;omega)
  have md:=total_mod_card t good
  rw [Nat.ModEq,Nat.mod_eq_of_lt (by omega : t.card<240)] at md
  rw [small_total] at eq
  exact ⟨t.card,total t/240,bound,by have d:=Nat.div_add_mod (total t) 240;omega⟩

theorem paired {n:ℕ} (above:78≤n%240) (below:n%240≤94) (cap:n+625≤340250525752):Rep n ↔ Rep (n+625):=by
  constructor
  · rintro ⟨s,pr,sum⟩
    obtain ⟨k,u,small,eq⟩:=sum_shape pr sum (by omega)
    have absent:5∉s:=by
      intro yes
      rw [if_pos yes] at eq
      split at eq <;> split at eq <;> omega
    refine ⟨insert 5 s,?_,?_⟩
    · intro p hp
      rcases mem_insert.mp hp with rfl|mem
      · decide
      · exact pr p mem
    · rw [sum_insert absent,←sum];omega
  · rintro ⟨s,pr,sum⟩
    obtain ⟨k,u,small,eq⟩:=sum_shape pr sum cap
    have present:5∈s:=by
      by_contra no
      rw [if_neg no] at eq
      split at eq <;> split at eq <;> omega
    refine ⟨s.erase 5,fun p hp=>pr p (mem_of_mem_erase hp),?_⟩
    have restore:=Finset.add_sum_erase s (fun p:ℕ=>p^4) present
    omega

theorem penultimate_missing : ¬Rep 340250525127:=by
  intro h
  have lifted:=paired (n:=340250525127) (by decide) (by decide) (by decide) |>.mp h
  exact NoePrior.boundary lifted

#print axioms paired
#print axioms penultimate_missing
end FourthKernel.Tail
