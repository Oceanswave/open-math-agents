import ComputableFixedSet
open private MinkowskiSeparation.Bisection.possible_fixed MinkowskiSeparation.Bisection.complete_extinction from SiblingExtinction
namespace MinkowskiSeparation.Bisection.Occupancy
open OMA.S_oeis_a048820 Set MinkowskiLocalSlopes.Mesh MixedGrowth.Chords

def straddling (v : Registers) : Bool:=decide (0≤v.2.2.1*v.2.2.2)
def findBracket : ℕ → Registers → Bool := Nat.rec (fun v=>decide (possible v) && straddling v)
  (fun _ prev v=>decide (possible v) && (straddling v || prev (left v) || prev (right v)))

theorem endpoint_sides {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) (fit : j≤2^n) :
    let y:ℝ:=(j:ℝ)/(2:ℝ)^n
    let E:ℤ:=(j:ℤ)*(vertex n j).2-(2:ℤ)^n*(vertex n j).1
    (E≤0 → f y≤y) ∧ (0≤E → y≤f y) := by
  let y:ℝ:=(j:ℝ)/2^n
  have unitY:y∈Icc (0:ℝ) 1:=⟨by dsimp[y];positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast fit)⟩
  have dp:0<((vertex n j).2:ℝ):=by exact_mod_cast positive n j
  have pm:0<(2:ℝ)^n:=by positivity
  obtain ⟨px,eq⟩:=mesh_value hf fit
  change f (point n j)=y at eq
  constructor
  · intro h
    have comp:y≤point n j:=by
      unfold y point
      rw [div_le_div_iff₀ pm dp]
      have q:=sub_nonpos.mp h
      rw [mul_comm ((2:ℤ)^n)] at q
      exact_mod_cast q
    exact (Orbit.increasing hf unitY px comp).trans_eq eq
  · intro h
    have comp:point n j≤y:=by
      unfold y point
      rw [div_le_div_iff₀ dp pm]
      have q:=sub_nonneg.mp h
      rw [mul_comm ((2:ℤ)^n)] at q
      exact_mod_cast q
    exact eq.symm.le.trans (Orbit.increasing hf px unitY comp)

theorem bracket_sound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (n j : ℕ) (fit : j<2^n)
    (certificate : straddling (encode (mesh n j))=true) : ∃ x∈cell n j, f x=x := by
  let L:ℝ:=(j:ℝ)/2^n
  let R:ℝ:=((j:ℝ)+1)/2^n
  let a:ℤ:=((2^n:ℕ):ℤ)*(vertex n j).1-(j:ℤ)*(vertex n j).2
  let b:ℤ:=((j:ℤ)+1)*(vertex n (j+1)).2-((2^n:ℕ):ℤ)*(vertex n (j+1)).1
  have nonneg:0≤a*b:=of_decide_eq_true certificate
  have l:=endpoint_sides hf n j fit.le
  have r:=endpoint_sides hf n (j+1) fit
  dsimp only at l r
  simp only [Nat.cast_add,Nat.cast_one] at r
  have ls:(0≤a → f L≤L) ∧ (a≤0 → L≤f L):=by
    dsimp only [a];push_cast;constructor <;> intro h
    · exact l.1 (by linarith only [h])
    · exact l.2 (by linarith only [h])
  have rs:(b≤0 → f R≤R) ∧ (0≤b → R≤f R):=by simpa only [b,Nat.cast_pow,Nat.cast_ofNat] using r
  have l0:0≤L:=by dsimp[L];positivity
  have lr:L≤R:=by dsimp[L,R];gcongr;linarith
  have r1:R≤1:=(div_le_one (by positivity)).mpr (by exact_mod_cast fit)
  have cont : ContinuousOn (fun t=>f t-t) (cell n j):=(hf.1.mono (fun _ h=>⟨l0.trans h.1,h.2.trans r1⟩)).sub continuousOn_id
  have lc:L∈cell n j:=⟨le_rfl,lr⟩
  have rc:R∈cell n j:=⟨lr,le_rfl⟩
  have O : ((fun t=>f t-t) '' (cell n j)).OrdConnected:=(isPreconnected_Icc.image _ cont).ordConnected
  have mid:(0:ℝ)∈((fun t=>f t-t) '' (cell n j)):=by
    rcases (mul_nonneg_iff.mp nonneg) with both|both
    · exact O.out ⟨_,lc,rfl⟩ ⟨_,rc,rfl⟩ ⟨sub_nonpos.mpr (ls.1 both.1),sub_nonneg.mpr (rs.2 both.2)⟩
    · exact O.out ⟨_,rc,rfl⟩ ⟨_,lc,rfl⟩ ⟨sub_nonpos.mpr (rs.1 both.2),sub_nonneg.mpr (ls.2 both.1)⟩
  obtain ⟨x,h,eq⟩:=mid
  exact ⟨x,h,sub_eq_zero.mp eq⟩

theorem find_sound {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) (t n j : ℕ) (fit : j<2^n)
    (hit : findBracket t (encode (mesh n j))=true) : ∃ x∈cell n j,f x=x := by
  induction t generalizing n j with
  | zero=>exact bracket_sound hf _ _ fit (Bool.and_eq_true_iff.mp hit).2
  | succ t ih=>
    rw [findBracket] at hit
    obtain ⟨_,cert⟩:=Bool.and_eq_true_iff.mp hit
    simp only [Bool.or_eq_true] at cert
    rcases cert with (now_ | l) | r
    · exact bracket_sound hf _ _ fit now_
    · rw [←encode_left,←mesh_left] at l
      obtain ⟨x,loc,fx⟩:=ih _ _ (by rw [pow_succ];omega) l
      exact ⟨x,children n j ▸ Or.inl loc,fx⟩
    · rw [←encode_right,←mesh_right] at r
      obtain ⟨x,loc,fx⟩:=ih _ _ (by rw [pow_succ];omega) r
      exact ⟨x,children n j ▸ Or.inr loc,fx⟩

theorem no_sound_iff {f : ℝ → ℝ} (hf : IsMinkowskiQuestionMark f) {k j : ℕ}
    (seeded : cell k j⊆cell 16 27549) (fit : j<2^k) :
    (∃ t,extinct t (encode (mesh k j))=true) ↔ ∀ x∈cell k j,f x≠x := by
  constructor
  · rintro ⟨t,dead⟩ x h fx
    have live:=survives_fixed hf (seeded h) fx _ _ t h
    simp [dead] at live
  · exact MinkowskiSeparation.Bisection.complete_extinction hf seeded fit

#print axioms endpoint_sides
#print axioms find_sound
#print axioms no_sound_iff
end MinkowskiSeparation.Bisection.Occupancy

