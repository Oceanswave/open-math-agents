import FullHistoryCertificates
import FullFirstReversalData
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

abbrev AngleBands:=List (ℚ×ℚ)
def inBands (x:ℝ) (B:AngleBands):Prop:=∃v∈B,(v.1:ℝ)≤x ∧ x≤(v.2:ℝ)

inductive AngularTree where
  | keep
  | done (w:HistoryStep)
  | split (l r:AngularTree)

def AngularTree.check (c:ℚ) (t:ℕ) (p s:Bool) (B:AngleBands) (a b:ℚ):AngularTree→Bool
  | .keep=>B.any (fun v=>decide (v.1≤a ∧ b≤v.2))
  | .done w=>w.check c a b 16 1 ⟨1,-1,-1⟩ ⟨0,1,1⟩ (fanTable c t p s a b)
  | .split l r=>l.check c t p s B a ((a+b)/2) && r.check c t p s B ((a+b)/2) b

theorem angular_sound {c:ℚ} {t:ℕ} {p s:Bool} {θ z M:ℝ} (zp:0≤z) (mp:0≤M)
    (hist:fullHistory c z M 16 1 ((⟨1,-1,-1⟩:SymbolicAncestor).eval θ) ((⟨0,1,1⟩:SymbolicAncestor).eval θ))
    (rows:∀a b:ℚ,0≤(a:ℝ) → (a:ℝ)≤θ → θ≤b → (b:ℝ)≤1 → ∀e∈fanTable c t p s a b,e.holds z M)
    (B:AngleBands) (w:AngularTree) (a b:ℚ) (ap:0≤(a:ℝ)) (low:(a:ℝ)≤θ) (high:θ≤b) (bp:(b:ℝ)≤1)
    (pass:w.check c t p s B a b=true):inBands θ B:=by
  induction w generalizing a b with
  | keep=>
    obtain ⟨v,mem,inc⟩:=List.any_eq_true.mp pass
    obtain ⟨L,U⟩:=of_decide_eq_true inc
    exact ⟨v,mem,(Rat.cast_le.mpr L).trans low,high.trans (Rat.cast_le.mpr U)⟩
  | done cert=>exact (history_sound low high zp mp cert 16 1 _ _ _ hist (rows a b ap low high bp) pass).elim
  | split l r ihl ihr=>
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp pass
    have mid:(((a+b)/2:ℚ):ℝ)=((a:ℝ)+b)/2:=by norm_cast
    by_cases cut:θ≤(((a+b)/2:ℚ):ℝ)
    · exact ihl _ _ ap low cut (by rw [mid];linarith only [low,high,bp]) left
    · exact ihr _ _ (by rw [mid];linarith only [ap,low,high]) (le_of_not_ge cut) high bp right

theorem classify_first_angle {c:ℚ} (pos:0<(c:ℝ)) (minimum:1/9≤(c:ℝ))
    (B:ℕ→Bool→Bool→AngleBands) (W:ℕ→Bool→Bool→AngularTree)
    (checked:∀k:Fin 8,∀p s:Bool,(W (k.val+1) p s).check c (k.val+1) p s (B (k.val+1) p s) 0 1=true)
    {t:ℕ} {θ z M:ℝ} (tp:0<t) (data:FirstFanData c θ z M t)
    (hist:fullHistory c z M 16 1 ⟨1-θ,-1,-1⟩ ⟨θ,1,1⟩):
    ∃p s:Bool,inBands θ (B t p s):=by
  have bound:=first_age_bound pos data
  have mult:=mul_le_mul_of_nonneg_right minimum (Nat.cast_nonneg t (α:=ℝ))
  have lt:t<9:=by exact_mod_cast (show (t:ℝ)<9 by linarith only [bound,mult])
  obtain ⟨p,s,rows⟩:=table_realizable pos.le data
  let k:Fin 8:=⟨t-1,by omega⟩
  have eq:k.val+1=t:=by dsimp [k];omega
  have check:=checked k p s
  rw [eq] at check
  refine ⟨p,s,angular_sound (pos.le.trans data.center) data.mass_pos.le ?_ rows _ _ 0 1 (by norm_num)
    (by exact_mod_cast data.theta_pos.le) (by exact_mod_cast data.theta_lt.le) (by norm_num) check⟩
  simpa [SymbolicAncestor.eval,sub_eq_add_neg] using hist
#print axioms angular_sound
#print axioms classify_first_angle
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
