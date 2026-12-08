import SlidingFourPotential
namespace MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour
open Finset

noncomputable def visits (x:ℝ):ℕ→Fin 8→ℕ
  | 0,_=>0
  | n+1,i=>visits x n i+(if cls x n=i then 1 else 0)

noncomputable def energy (x:ℝ) (n:ℕ):ℕ:=∑ i:Fin 8,reward i*visits x n i
noncomputable def bank (x:ℝ) (n:ℕ):ℕ:=rank x n+rank x (n+1)+rank x (n+2)+rank x (n+3)+
  rank x (n+4)+rank x (n+5)+rank x (n+6)+rank x (n+7)

theorem energy_next (x:ℝ) (n:ℕ):energy x (n+1)=energy x n+reward (cls x n):=by
  simp only [energy,visits,Nat.mul_add,sum_add_distrib]
  congr 1
  simp [mul_ite]

theorem telescopes (x:ℝ) (n:ℕ):energy x n+boundary x 0+bank x 0≤bank x n+boundary x n:=by
  induction n with
  | zero=>simp [energy,visits,Nat.add_comm]
  | succ n ih=>
    have h:=rank_budget x n
    rw [energy_next]
    unfold bank at ih ⊢
    simp only [Nat.add_assoc,Nat.reduceAdd] at *
    omega

theorem budget_of_rank {x:ℝ} {c:ℕ} (cap:∀ k:ℕ,rank x k≤64*(k+c)) (n:ℕ):
    energy x n≤512*n+(512*c+2739):=by
  have h:=telescopes x n
  have b:boundary x n≤947:=potential_max ⟨_,Nat.mod_lt _ (by decide)⟩
  unfold bank at h
  have h0:=cap n;have h1:=cap (n+1);have h2:=cap (n+2);have h3:=cap (n+3)
  have h4:=cap (n+4);have h5:=cap (n+5);have h6:=cap (n+6);have h7:=cap (n+7)
  omega

theorem rank_of_area {x:ℝ} {c:ℕ} (cap:∀ k:ℕ,area k (indexAt x k)≤2^(k+c)) (k:ℕ):
    rank x k≤64*(k+c):=by
  have ap:0<area k (indexAt x k):=Nat.mul_pos (positive _ _) (positive _ _)
  have powle:= (Nat.log2_self_le (pow_pos ap 64).ne').trans (Nat.pow_le_pow_left (cap k) 64)
  rw [←pow_mul,Nat.mul_comm (k+c)] at powle
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp powle

theorem rare_pair (x:ℝ) (n:ℕ):∃ i:Fin 8,i≠0 ∧ 4123*visits x n i≤energy x n:=by
  let S:Finset (Fin 8):=Finset.univ.erase 0
  have ne:S.Nonempty:=⟨1,by decide⟩
  obtain ⟨i,hi,min_⟩:=Finset.exists_min_image S (visits x n) ne
  refine ⟨i,(Finset.mem_erase.mp hi).1,?_⟩
  rw [←reward_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j _
  by_cases z:j=0
  · simp [z,reward_zero]
  · exact Nat.mul_le_mul_left _ (min_ j (Finset.mem_erase.mpr ⟨z,Finset.mem_univ _⟩))

#print axioms telescopes
#print axioms budget_of_rank
#print axioms rare_pair
end MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour

