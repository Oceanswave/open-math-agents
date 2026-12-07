import SeparationFans
open private MinkowskiSeparation.control from SeparationPruning
open private MinkowskiSeparation.mid_sound from SeparationBranch
namespace MinkowskiSeparation
open Set OMA.S_oeis_a048820

def InWindows (m j : ℕ) (y : ℝ) : Prop :=
  ((j:ℝ) ≤ m*y ∧ m*y ≤ j+2) ∨ ((m:ℝ)-j-2 ≤ m*y ∧ m*y ≤ m-j)

def fits (m j : ℕ) (s : Box) : Prop :=
  s.m=m ∧ ((j ≤ s.j ∧ s.j+1 ≤ j+2) ∨ (m ≤ s.j+j+2 ∧ s.j+1+j ≤ m))

def Confined (m j : ℕ) (s : Box) : Prop :=
  ∀ {n i : ℕ}, i<2^n → s=mesh n i → ∀ {f : ℝ→ℝ}, IsMinkowskiQuestionMark f →
    ∀ p q : ℕ, Interior s p q → ¬Except ((p:ℝ)/q) →
      |f ((p:ℝ)/q)-(p:ℝ)/q| ≤ 1/(2*(q:ℝ)^2) → InWindows m j (f ((p:ℝ)/q))

private theorem meets {m j s} (win : fits m j s) : Confined m j s := by
  intro n i hi es f hf p q h regular bad
  obtain ⟨eq,cut⟩:=win
  subst m
  obtain ⟨low,high⟩:=MinkowskiSeparation.control hi es hf h
  have mp : 0<(s.m:ℝ):=by exact_mod_cast h.mp
  have low':=(div_le_iff₀ mp).mp low
  have high':=(le_div_iff₀ mp).mp high
  rcases cut with ⟨a,b⟩|⟨a,b⟩
  · left
    have u : (j:ℝ) ≤ s.j:=by exact_mod_cast a
    have v : (s.j:ℝ)+1 ≤ j+2:=by exact_mod_cast b
    constructor <;> nlinarith only [low',high',u,v]
  · right
    have u : (s.m:ℝ) ≤ (s.j:ℝ)+j+2:=by exact_mod_cast a
    have v : (s.j:ℝ)+1+j ≤ s.m:=by exact_mod_cast b
    constructor <;> nlinarith only [low',high',u,v]

private theorem cleared {m j s} (all : ∀ Q,Good Q s) : Confined m j s := by
  intro n i hi es f hf p q h regular bad
  exact ((not_lt_of_ge bad) ((all q hi es hf p q le_rfl h).resolve_left regular)).elim

private theorem fork {m j s} (mid : midPass s) (l : Confined m j s.left)
    (r : Confined m j s.right) : Confined m j s := by
  intro n i hi es f hf p q h regular bad
  rcases lt_trichotomy (p*(s.b+s.d)) ((s.a+s.c)*q) with low|e|high
  · apply l (n:=n+1) (i:=2*i) (by rw [pow_succ];omega) (by rw [mesh_left,←es]) hf p q _ regular bad
    exact ⟨h.bp,Nat.add_pos_left h.bp _,Nat.mul_pos (by decide) h.mp,h.qp,h.first,low,
      (by change s.b*(s.a+s.c)=s.a*(s.b+s.d)+1;nlinarith only [h.determinant])⟩
  · exact ((not_lt_of_ge bad) ((MinkowskiSeparation.mid_sound h mid e hi es hf).resolve_left regular)).elim
  · apply r (n:=n+1) (i:=2*i+1) (by rw [pow_succ];omega) (by rw [mesh_right,←es]) hf p q _ regular bad
    exact ⟨Nat.add_pos_left h.bp _,h.dp,Nat.mul_pos (by decide) h.mp,h.qp,(by simpa only [Box.right,Nat.mul_comm p] using high),h.last,
      (by change (s.b+s.d)*s.c=(s.a+s.c)*s.d+1;nlinarith only [h.determinant])⟩

instance {s} : Decidable (FanL s) := by unfold FanL;infer_instance
instance {s} : Decidable (FanR s) := by unfold FanR;infer_instance
instance {m j s} : Decidable (fits m j s) := by unfold fits;infer_instance

def windowCheck (m j : ℕ) : ℕ→Box→Bool
  | 0,_=>false
  | h+1,s=>if fits m j s ∨ above s ∨ below s ∨ FanL s ∨ FanR s then true
    else decide (midPass s) && windowCheck m j h s.left && windowCheck m j h s.right

theorem window_sound {m j fuel s} (ok : windowCheck m j fuel s=true) : Confined m j s := by
  induction fuel generalizing s with
  | zero=>simp [windowCheck] at ok
  | succ fuel ih=>
    rw [windowCheck] at ok
    split at ok
    next closed=>
      rcases closed with win|pos|neg|left|right
      · exact meets win
      · exact cleared (fun Q=>@above_sound Q s pos)
      · exact cleared (fun Q=>@below_sound Q s neg)
      · exact cleared (fun Q=>@fan_left s Q left)
      · exact cleared (fun Q=>@fan_right s Q right)
    next =>
      obtain ⟨⟨m,l⟩,r⟩:=by simpa only [Bool.and_eq_true] using ok
      exact fork (of_decide_eq_true m) (ih l) (ih r)

theorem confinement {m j} (h : Confined m j root) {f : ℝ→ℝ} (hf : IsMinkowskiQuestionMark f)
    {p q : ℕ} (hp : 0<p) (hpq : p<q) (regular : ¬Except ((p:ℝ)/q))
    (bad : |f ((p:ℝ)/q)-(p:ℝ)/q| ≤ 1/(2*(q:ℝ)^2)) : InWindows m j (f ((p:ℝ)/q)) :=
  h (n:=0) (i:=0) (by decide) rfl hf p q
    ⟨by decide,by decide,by decide,by omega,by simpa [root] using hp,by simpa [root] using hpq,by decide⟩ regular bad
#print axioms confinement
end MinkowskiSeparation

