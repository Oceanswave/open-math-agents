import DyadicOrbit
open private OMA.R_oeis_a048820_R1.branch_value from OMAReductions.R_oeis_a048820_R1
namespace MinkowskiLocalSlopes.Mesh.Orbit
open Set Filter OMA.S_oeis_a048820
open scoped Topology

private theorem endpoint_signs {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) :
    f (5/12)<5/12 ∧ 3/7<f (3/7) := by
  have lo:=OMA.R_oeis_a048820_R1.branch_value hf (t:=0) (by norm_num)
  have hi:=OMA.R_oeis_a048820_R1.branch_value hf (t:=1) (by norm_num)
  rw [hf.2.1] at lo
  rw [hf.2.2.1] at hi
  norm_num at lo hi
  constructor <;> linarith

private theorem between {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {a b : ℝ}
    (ha : 0≤a) (hb : b≤1) (ab : a≤b) (left : f a≤a) (right : b≤f b) :
    ∃ t∈Icc a b, f t=t := by
  let g:=fun z=>f z-z
  have sub : Icc a b ⊆ Icc (0:ℝ) 1:=fun _ h=>⟨ha.trans h.1,h.2.trans hb⟩
  have each : ContinuousOn g (Icc a b):=(hf.1.mono sub).sub continuousOn_id
  obtain ⟨z,hz,eq⟩:=intermediate_value_Icc ab each (show (0:ℝ)∈Icc (g a) (g b) from ⟨sub_nonpos.mpr left,sub_nonneg.mpr right⟩)
  exact ⟨z,hz,sub_eq_zero.mp eq⟩

private theorem orbit_limit {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {r e : ℝ}
    (l : 0<r-e) (u : r+e<1/2) (stays : ∀ n : ℕ, |(f^[n]) r-r|≤e) :
    ∃ z∈Ioo (0:ℝ) (1/2),f z=z ∧ (f r≤r → z≤r) ∧ (r<f r → r≤z) := by
  let v := fun i : ℕ=>(f^[i]) r
  have next (i : ℕ) : v (i+1)=f (v i) := Function.iterate_succ_apply' f i r
  have bounds (i : ℕ) : v i∈Icc (r-e) (r+e) := by
    obtain ⟨a,b⟩:=abs_le.mp (stays i)
    change r-e≤(f^[i]) r ∧ (f^[i]) r≤r+e
    constructor <;> linarith
  have domain (i : ℕ) : v i∈Icc (0:ℝ) 1 := ⟨l.le.trans (bounds i).1,by linarith [(bounds i).2]⟩
  have fixed {z : ℝ} (conv : Tendsto v atTop (𝓝 z)) : z∈Ioo (0:ℝ) (1/2) ∧ f z=z := by
    have mem:=isClosed_Icc.mem_of_tendsto conv (Eventually.of_forall bounds)
    have mz : z∈Icc (0:ℝ) 1:=⟨l.le.trans mem.1,by linarith [mem.2]⟩
    have shifted : Tendsto (fun i=>f (v i)) atTop (𝓝 z) := by
      simpa only [Function.comp_def,next] using conv.comp (tendsto_add_atTop_nat 1)
    have con := (hf.1 z mz).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨conv,Eventually.of_forall domain⟩)
    exact ⟨⟨l.trans_le mem.1,mem.2.trans_lt u⟩,tendsto_nhds_unique con shifted⟩
  by_cases down : f r≤r
  · have dec : Antitone v := by
      apply antitone_nat_of_succ_le
      intro n
      induction n with
      | zero=>exact down
      | succ n ih=>exact (next (n+1)) ▸ (show f (v (n+1))≤v (n+1) from (increasing hf (domain (n+1)) (domain n) ih).trans_eq (next n).symm)
    have bdd : BddBelow (range v):=⟨r-e,by rintro _ ⟨i,rfl⟩;exact (bounds i).1⟩
    obtain ⟨inside_,eq⟩:=fixed (tendsto_atTop_ciInf dec bdd)
    exact ⟨_,inside_,eq,fun _=>ciInf_le bdd 0,fun h=>False.elim ((not_lt_of_ge down) h)⟩
  · have inc : Monotone v := by
      apply monotone_nat_of_le_succ
      intro n
      induction n with
      | zero=>exact le_of_lt (lt_of_not_ge down)
      | succ n ih=>exact (next (n+1)) ▸ (show v (n+1)≤f (v (n+1)) from (next n).trans_le (increasing hf (domain n) (domain (n+1)) ih))
    have bdd : BddAbove (range v):=⟨r+e,by rintro _ ⟨i,rfl⟩;exact (bounds i).2⟩
    obtain ⟨inside_,eq⟩:=fixed (tendsto_atTop_ciSup inc bdd)
    exact ⟨_,inside_,eq,fun h=>False.elim (down h),fun _=>le_ciSup bdd 0⟩

theorem bracket {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f) {r e : ℝ}
    (mem : r∈Ioo (5/12:ℝ) (3/7)) (lo : 0<r-e) (hi : r+e<1/2)
    (stays : ∀ n : ℕ, |(f^[n]) r-r|≤e) :
    ∃ a∈Ioo (0:ℝ) (1/2), ∃ b∈Ioo (0:ℝ) (1/2), f a=a ∧ f b=b ∧ a≤r ∧ r≤b := by
  obtain ⟨z,hz,eq,down,up⟩:=orbit_limit hf lo hi stays
  obtain ⟨l,u⟩:=endpoint_signs hf
  by_cases le : f r≤r
  · obtain ⟨t,ht,ft⟩:=between hf (by linarith [mem.1]) (b:=3/7) (by norm_num) mem.2.le le u.le
    exact ⟨z,hz,t,⟨by linarith [ht.1,mem.1],by linarith [ht.2]⟩,eq,ft,down le,ht.1⟩
  · obtain ⟨t,ht,ft⟩:=between hf (a:=5/12) (by norm_num) (by linarith [mem.2]) mem.1.le l.le (le_of_lt (lt_of_not_ge le))
    exact ⟨t,⟨by linarith [ht.1],by linarith [ht.2,mem.2]⟩,z,hz,ft,eq,ht.2,up (lt_of_not_ge le)⟩
end MinkowskiLocalSlopes.Mesh.Orbit

