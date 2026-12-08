import FiveDigitGrowth
import CenteredItinerary
import TwoSidedFiniteCriterion
namespace MinkowskiLocalSlopes.Mesh.Blocks.Base32
open MinkowskiSeparation MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
open MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 Set Filter Finset
open scoped Topology

theorem rare_at_bounded_area {x:ℝ} {K:ℕ}
    (bound:∀ m:ℕ,area (5*m) (indexAt x (5*m))≤K*2^(5*m)):
    ∃ i:Fin 32,∀ M:ℕ,∃ m>M,161*digitCount x m i < 5*m+(K+1):=by
  classical
  have some_ (m:ℕ):∃ i:Fin 32,161*digitCount x m i < 5*m+(K+1):=by
    apply cheap_rare
    rw [pow_add,mul_comm ((2:ℕ)^(5*m))]
    have hk:K<2^(K+1):=(Nat.lt_succ_self K).trans (Nat.lt_two_pow_self)
    exact (bound m).trans_lt (Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos _))
  by_contra! stop
  choose last cap using stop
  let M:=Finset.univ.sup last+1
  obtain ⟨i,hi⟩:=some_ M
  have mx:last i≤Finset.univ.sup last:=Finset.le_sup (Finset.mem_univ i)
  exact (not_lt_of_ge (cap i M (by dsimp [M];omega))) hi

theorem rare_not_normal {x:ℝ} {c:ℕ} {i:Fin 32}
    (rare:∀ M:ℕ,∃ m>M,161*digitCount x m i < 5*m+c):¬SimplyNormal32 x:=by
  intro normal
  obtain ⟨N,h⟩:=eventually_atTop.mp ((normal i).eventually_const_lt (by norm_num : (311/10000:ℝ)<1/32))
  obtain ⟨m,late,low⟩:=rare (N+10000*c)
  have hm:0 < m:=by omega
  have frac:=h m (by omega)
  have num:311*(m:ℝ)<10000*digitCount x m i:=by
    have gap:=(lt_div_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)).mp frac
    linarith only [gap]
  have nat:311*m<10000*digitCount x m i:=by exact_mod_cast num
  omega

theorem lower_rare_digit {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ x∈Icc a b,f x=x ∧ ∃ c:ℕ,∃ i:Fin 32,∀ M:ℕ,∃ m>M,161*digitCount x m i < 5*m+c:=by
  obtain ⟨x,there,fx,K,cap⟩:=bounded_witness hf ha hb ab fa fb
  have xp:0≤x:=ha.1.le.trans there.1
  have xu:x<1:=by linarith [there.2,hb.2]
  have areaCap (m:ℕ):area (5*m) (indexAt x (5*m))≤K*2^(5*m):=by
    let n:=5*m
    let i:=indexAt x n
    have pos:0≤(2:ℝ)^n*x:=mul_nonneg (by positivity) xp
    have loc:Located n i x:=⟨Nat.floor_le pos,(Nat.lt_floor_add_one _).le⟩
    have fit:i<2^n:=by
      apply (Nat.floor_lt pos).mpr
      push_cast
      simpa using mul_lt_mul_of_pos_left xu (by positivity : (0:ℝ)<2^n)
    have maxsq:=cap n i fit loc
    change (mesh n i).b*(mesh n i).d≤_
    exact (Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)).trans (by simpa only [denMax,pow_two] using maxsq)
  obtain ⟨i,low⟩:=rare_at_bounded_area areaCap
  exact ⟨x,there,fx,K+1,i,low⟩

theorem lower_abnormal {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) (two:twoLower f):
    ∃ x∈Ioo (5/12:ℝ) (3/7),f x=x ∧ ¬SimplyNormal32 x:=by
  obtain ⟨a,ha,b,hb,ab,fa,fb⟩:=two
  obtain ⟨x,h,fx,c,i,r⟩:=lower_rare_digit hf ⟨by linarith [ha.1],by linarith [ha.2]⟩
    ⟨by linarith [hb.1],by linarith [hb.2]⟩ ab fa fb
  exact ⟨x,⟨ha.1.trans_le h.1,h.2.trans_lt hb.2⟩,fx,rare_not_normal r⟩

#print axioms rare_at_bounded_area
#print axioms rare_not_normal
#print axioms lower_rare_digit
#print axioms lower_abnormal
end MinkowskiLocalSlopes.Mesh.Blocks.Base32

