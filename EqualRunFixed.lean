import SlidingFourFixed
import EqualRunGrowth
namespace MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
open MinkowskiSeparation MinkowskiSeparation.CenterGrowth MinkowskiSeparation.Jump
open MinkowskiSeparation.MixedGrowth.Chords OMA.S_oeis_a048820 Set Filter Finset
open SlidingFour
open scoped Topology

theorem bounded_rank_witness {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ x∈Icc a b,f x=x ∧ ∃ c:ℕ,∀ n:ℕ,rank x n≤64*(n+c):=by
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
  exact ⟨x,mem,fx,_,rank_of_area areaCap⟩


theorem runs_between (T:RunCertificate) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f) {a b:ℝ}
    (ha:a∈Ioo (0:ℝ) (1/2)) (hb:b∈Ioo (0:ℝ) (1/2)) (ab:a<b) (fa:f a=a) (fb:f b=b):
    ∃ x∈Icc a b,f x=x ∧ ∃ C:ℕ,∀ n:ℕ,210*n≤553*constantWindows x n+C:=by
  obtain ⟨x,bet,fx,c,cap⟩:=bounded_rank_witness hf ha hb ab fa fb
  exact ⟨x,bet,fx,_,constant_lower T cap⟩

def unboundedRunDeficit (x:ℝ):Prop:=∀ C:ℕ,∃ n:ℕ,553*constantWindows x n+C<210*n

theorem fair_run_deficit {x:ℝ}
    (fair:Tendsto (fun n:ℕ=>(constantWindows x n:ℝ)/n) atTop (𝓝 (3/8:ℝ))):unboundedRunDeficit x:=by
  obtain ⟨M,h⟩:=eventually_atTop.mp (fair.eventually_lt_const (by norm_num : (3/8:ℝ)<209/553))
  intro C
  let n:=M+C+1
  have late:M≤n:=by dsimp [n];omega
  have cn:C<n:=by dsimp [n];omega
  have pos:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have cmp:=(div_lt_div_iff₀ pos (by norm_num : (0:ℝ)<553)).mp (h n late)
  have real:553*(constantWindows x n:ℝ)<209*(n:ℝ):=by linarith only [cmp]
  have nat_:553*constantWindows x n<209*n:=by exact_mod_cast real
  exact ⟨n,by omega⟩

theorem five_of_run_deficit (T:RunCertificate) (each:∀ f:ℝ→ℝ,IsMinkowskiQuestionMark f →
    ∀ x∈Ioo (5/12:ℝ) (3/7),f x=x → unboundedRunDeficit x):type_of% @OMA.S_oeis_a048820.main:=by
  apply five_iff_signed_covers.mpr
  intro f hf
  apply (unique_iff_signed_covers hf).mp
  rintro ⟨a,ha,b,hb,ab,fa,fb⟩
  have half {v:ℝ} (hv:v∈Ioo (5/12:ℝ) (3/7)):v∈Ioo (0:ℝ) (1/2):=⟨by linarith [hv.1],by linarith [hv.2]⟩
  obtain ⟨x,between,fx,C,bound⟩:=runs_between T hf (half ha) (half hb) ab fa fb
  obtain ⟨n,low⟩:=each f hf x ⟨ha.1.trans_le between.1,between.2.trans_lt hb.2⟩ fx C
  exact (not_lt_of_ge (bound n)) low

#print axioms bounded_rank_witness
#print axioms runs_between
#print axioms fair_run_deficit
#print axioms five_of_run_deficit
end MinkowskiLocalSlopes.Mesh.Blocks.RunFrequency
