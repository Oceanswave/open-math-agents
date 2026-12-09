import IntegerOrbitChains
import SplitImageHull
namespace MinkowskiSeparation.LevelTest
open Set OMA.S_oeis_a048820 MinkowskiLocalSlopes.Mesh MixedGrowth MixedGrowth.Chords

def lowerQ (s:Box):ℚ:=max (5/12) (max ((s.j:ℚ)/s.m) ((s.a:ℚ)/s.b))
def upperQ (s:Box):ℚ:=min (3/7) (min (((s.j:ℚ)+1)/s.m) ((s.c:ℚ)/s.d))
def codeQ (v:ℚ):ℕ×ℕ:=(v.num.toNat,v.den)
def failedChain (s:Box) (rs:List (ℕ×ℕ)):Bool:=
  let l:=codeQ (lowerQ s);let r:=codeQ (upperQ s);let p:=2*s.j+1;let q:=2*s.m
  checkChain true l.1 l.2 rs p q || checkChain false r.1 r.2 rs p q ||
    checkChain false p q rs l.1 l.2 || checkChain true p q rs r.1 r.2

theorem band_endpoints (n i:ℕ):splitBand n i=Icc ((lowerQ (mesh n i):ℚ):ℝ) ((upperQ (mesh n i):ℚ):ℝ):=by
  unfold splitBand lowerQ upperQ
  push_cast
  simp only [mesh,point,Nat.cast_pow,Nat.cast_ofNat]

private theorem code_value (v:ℚ) (V:v∈Icc (0:ℚ) 1):
    0<(codeQ v).2 ∧ (codeQ v).1≤(codeQ v).2 ∧ (((codeQ v).1:ℝ)/(codeQ v).2)=(v:ℝ):=by
  have e:(v.num.toNat:ℝ)=(v.num:ℝ):=by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr V.1)
  have eq:((v.num.toNat:ℝ)/v.den)=(v:ℝ):=by rw [e,Rat.cast_def]
  refine ⟨v.den_pos,?_,eq⟩
  have top:(v:ℝ)≤1:=by exact_mod_cast V.2
  rw [←eq] at top
  exact_mod_cast (div_le_one (by exact_mod_cast v.den_pos : 0<(v.den:ℝ))).mp top

private theorem unit_bounds {n i:ℕ} (fit:i<2^n) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    lowerQ (mesh n i)∈Icc (0:ℚ) 1 ∧ upperQ (mesh n i)∈Icc (0:ℚ) 1:=by
  let s:=mesh n i
  have P:0<(s.m:ℚ):=by change 0<((2^n:ℕ):ℚ);positivity
  have realBound:((s.a:ℝ)/s.b)≤1:=(mesh_value hf fit.le).1.2
  have lb:((s.a:ℚ)/s.b)≤1:=by
    apply (Rat.cast_le (K:=ℝ)).mp
    push_cast
    exact realBound
  have j:((s.j:ℚ)/s.m)≤1:=(div_le_one P).mpr (by exact_mod_cast fit.le)
  change max (5/12:ℚ) (max ((s.j:ℚ)/s.m) ((s.a:ℚ)/s.b))∈Icc 0 1 ∧
    min (3/7:ℚ) (min (((s.j:ℚ)+1)/s.m) ((s.c:ℚ)/s.d))∈Icc 0 1
  exact ⟨⟨(by norm_num : (0:ℚ)≤5/12).trans (le_max_left ..),max_le (by norm_num) (max_le j lb)⟩,
    ⟨le_min (by norm_num) (le_min (by positivity) (by positivity)),(min_le_left ..).trans (by norm_num : (3/7:ℚ)≤1)⟩⟩

theorem integer_split_escape {n i:ℕ} (fit:i<2^n) {f:ℝ→ℝ} (hf:IsMinkowskiQuestionMark f):
    let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
    (∃k:ℕ,¬((f^[k]) z∈splitBand n i ∧ z∈(f^[k]) '' splitBand n i)) ↔
    ∃rs:List (ℕ×ℕ),failedChain (mesh n i) rs=true:=by
  let s:=mesh n i
  let z:=((2*i+1:ℕ):ℝ)/2^(n+1)
  let l:ℝ:=lowerQ s;let r:ℝ:=upperQ s
  have P:2*s.j+1≤2*s.m:=by change 2*i+1≤2*2^n;omega
  have Q:0<2*s.m:=Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have val:((2*s.j+1:ℕ):ℝ)/(2*s.m:ℕ)=z:=by dsimp [s,z,mesh];push_cast;rw [pow_succ,mul_comm (2:ℝ) (2^n)]
  obtain ⟨ll,rr⟩:=unit_bounds fit hf
  obtain ⟨lp,lf,lv⟩:=code_value (lowerQ s) ll
  obtain ⟨rp,rf,rv⟩:=code_value (upperQ s) rr
  have LM:l∈Icc (0:ℝ) 1:=⟨by dsimp only [l];exact_mod_cast ll.1,by dsimp only [l];exact_mod_cast ll.2⟩
  have RM:r∈Icc (0:ℝ) 1:=⟨by dsimp only [r];exact_mod_cast rr.1,by dsimp only [r];exact_mod_cast rr.2⟩
  have band:splitBand n i=Icc l r:=band_endpoints n i
  have cert (k:ℕ):
      ((f^[k]) z<l ∨ r<(f^[k]) z ∨ z<(f^[k]) l ∨ (f^[k]) r<z) ↔
      ∃rs:List (ℕ×ℕ),rs.length=k ∧ failedChain s rs=true:=by
    have A:=integer_orbit_comparison Q lp P lf hf true k
    have B:=integer_orbit_comparison Q rp P rf hf false k
    have C:=integer_orbit_comparison lp Q lf P hf false k
    have D:=integer_orbit_comparison rp Q rf P hf true k
    rw [val,lv] at A C;rw [val,rv] at B D
    simp only [before,Bool.false_eq_true,if_false,if_true] at A B C D
    change _ ↔ ∃rs:List (ℕ×ℕ),rs.length=k ∧ failedChain s rs=true
    rw [show l=((lowerQ s:ℚ):ℝ) from rfl,show r=((upperQ s:ℚ):ℝ) from rfl,A,B,C,D]
    simp only [failedChain,Bool.or_eq_true]
    grind
  have maps:MapsTo f (Icc (0:ℝ) 1) (Icc 0 1):=fun _ h=>unit_iterate hf h 1
  change (∃k:ℕ,¬((f^[k]) z∈_ ∧ z∈(f^[k]) '' _)) ↔ _
  rw [band]
  constructor
  · rintro ⟨k,out⟩
    by_cases lr:l≤r
    · have cov:=intermediate_value_Icc lr ((hf.1.iterate maps k).mono (show Icc l r⊆Icc (0:ℝ) 1 from fun t h=>⟨LM.1.trans h.1,h.2.trans RM.2⟩))
      have h:(f^[k]) z<l ∨ r<(f^[k]) z ∨ z<(f^[k]) l ∨ (f^[k]) r<z:=by
        by_contra! no;exact out ⟨⟨no.1,no.2.1⟩,cov ⟨no.2.2.1,no.2.2.2⟩⟩
      obtain ⟨rs,_,ok⟩:=(cert k).mp h;exact ⟨rs,ok⟩
    · have h:z<l ∨ r<z:=by grind
      obtain ⟨rs,_,ok⟩:=(cert 0).mp (by simpa using (h.imp_right (fun a=>Or.inl a) : z<l ∨ r<z ∨ z<l ∨ r<z))
      exact ⟨rs,ok⟩
  · rintro ⟨rs,ok⟩
    refine ⟨rs.length,?_⟩
    rintro ⟨h,⟨t,ht,eq⟩⟩
    have T:t∈Icc (0:ℝ) 1:=⟨LM.1.trans ht.1,ht.2.trans RM.2⟩
    have lo:=ordered_iterate hf LM T ht.1 rs.length
    have hi:=ordered_iterate hf T RM ht.2 rs.length
    rw [eq] at lo hi
    rcases (cert rs.length).mpr ⟨rs,rfl,ok⟩ with a|b|c|d
    · exact a.not_ge h.1
    · exact b.not_ge h.2
    · exact c.not_ge lo
    · exact d.not_ge hi
#print axioms integer_split_escape
end MinkowskiSeparation.LevelTest
