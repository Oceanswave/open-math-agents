import SlidingFourBudget
namespace MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour
open MinkowskiSeparation MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
open MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 Set Filter Finset
open scoped Topology

theorem secondary_budget {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ x∈Icc a b,f x=x ∧ ∃ C:ℕ,∀ n:ℕ,energy x n≤512*n+C:=by
  obtain ⟨x,mem,fx,K,cap⟩:=bounded_witness hf ha hb ab fa fb
  have xp:0≤x:=ha.1.le.trans mem.1
  have xu:x<1:=by linarith [mem.2,hb.2]
  have areaCap (n:ℕ):area n (indexAt x n)≤2^(n+(K+1)):=by
    let i:=indexAt x n
    have p:0≤(2:ℝ)^n*x:=mul_nonneg (by positivity) xp
    have loc:Located n i x:=⟨Nat.floor_le p,(Nat.lt_floor_add_one _).le⟩
    have fit:i<2^n:=by
      apply (Nat.floor_lt p).mpr
      push_cast
      simpa using mul_lt_mul_of_pos_left xu (by positivity : (0:ℝ)<2^n)
    have mx:=cap n i fit loc
    have old:area n i≤K*2^n:=by
      change (mesh n i).b*(mesh n i).d≤_
      exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans (by simpa only [denMax,pow_two] using mx)
    apply old.trans
    rw [pow_add,mul_comm ((2:ℕ)^n)]
    exact Nat.mul_le_mul_right _ ((Nat.lt_succ_self K).trans Nat.lt_two_pow_self).le
  exact ⟨x,mem,fx,_,budget_of_rank (rank_of_area areaCap)⟩

theorem rare_infinitely {x:ℝ} {C:ℕ} (bound:∀ n:ℕ,energy x n≤512*n+C):
    ∃ i:Fin 8,i≠0 ∧ ∀ M:ℕ,∃ n>M,4123*visits x n i≤512*n+C:=by
  by_contra! stop
  have last (i:Fin 8):∃ M:ℕ,∀ n>M,i≠0 → 512*n+C<4123*visits x n i:=by
    by_cases z:i=0
    · exact ⟨0,fun _ _ ne=>False.elim (ne z)⟩
    · obtain ⟨M,h⟩:=stop i z
      exact ⟨M,fun n hn _=>h n hn⟩
  choose cutoff obstruct using last
  let N:=Finset.univ.sup cutoff+1
  obtain ⟨i,ne,weak⟩:=rare_pair x N
  have le:cutoff i≤Finset.univ.sup cutoff:=Finset.le_sup (Finset.mem_univ i)
  exact (not_lt_of_ge (weak.trans (bound N))) (obstruct i N (by dsimp [N];omega) ne)

def uniformChanges (x:ℝ):Prop:=∀ i:Fin 8,i≠0 → Tendsto (fun n:ℕ=>(visits x n i:ℝ)/n) atTop (𝓝 (1/8:ℝ))

theorem deficit_precludes_uniform {x:ℝ} {C:ℕ} {i:Fin 8} (ne:i≠0)
    (rare:∀ M:ℕ,∃ n>M,4123*visits x n i≤512*n+C):¬uniformChanges x:=by
  intro uniform
  obtain ⟨M,h⟩:=eventually_atTop.mp ((uniform i ne).eventually_const_lt (by norm_num : (513/4123:ℝ)<1/8))
  obtain ⟨n,late,low⟩:=rare (M+C+1)
  have np:0<n:=by omega
  have cmp:=h n (by omega)
  have frac:513*(n:ℝ)<4123*(visits x n i:ℝ):=by
    have k:=(div_lt_div_iff₀ (by norm_num : (0:ℝ)<4123) (by exact_mod_cast np : (0:ℝ)<n)).mp cmp
    linarith only [k]
  have natural:513*n<4123*visits x n i:=by exact_mod_cast frac
  omega

theorem five_of_uniform_changes (each:∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → uniformChanges x):type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_signed_covers.mpr
  intro f hf
  apply (unique_iff_signed_covers hf).mp
  rintro ⟨a,ha,b,hb,ab,fa,fb⟩
  have half {v:ℝ} (hv:v∈Ioo (5/12:ℝ) (3/7)):v∈Ioo (0:ℝ) (1/2):=⟨by linarith [hv.1],by linarith [hv.2]⟩
  obtain ⟨x,between,fx,C,bound⟩:=secondary_budget hf (half ha) (half hb) ab fa fb
  obtain ⟨i,ne,hit⟩:=rare_infinitely bound
  exact deficit_precludes_uniform ne hit (each f hf x ⟨ha.1.trans_le between.1,between.2.trans_lt hb.2⟩ fx)

#print axioms secondary_budget
#print axioms rare_infinitely
#print axioms deficit_precludes_uniform
#print axioms five_of_uniform_changes
end MinkowskiLocalSlopes.Mesh.Blocks.SlidingFour

