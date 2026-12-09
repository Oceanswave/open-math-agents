import FullFareyHistory
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

theorem history_heads {n age:ℕ} {c z M:ℝ} {L R:AncestorVector} (H:fullHistory c z M n age L R):
    L.good c z M ∧ R.good c z M ∧ boxTests c z M age L R:=by
  cases n with
  | zero=>exact H
  | succ n=>exact ⟨H.1,H.2.1,H.2.2.1⟩

inductive HistoryStep where
  | lin (i j k:ℕ)
  | emptyL | emptyR
  | advance (l r:HistoryStep)
  | cut (left:Bool) (pos neg:HistoryStep)
  | probe (p:List Bool) (pos neg:HistoryStep)
  deriving Inhabited

def HistoryStep.check (c a b:ℚ):HistoryStep→ℕ→ℕ→SymbolicAncestor→SymbolicAncestor→List Inequality→Bool
  | .lin i j k,_,_,_,_,rows=>incompatible (rows[i]?.getD ⟨0,0,0⟩) (rows[j]?.getD ⟨0,0,0⟩) (rows[k]?.getD ⟨0,0,0⟩)
  | .emptyL,_,_,L,_,_=>decide (L.hi a b≤0)
  | .emptyR,_,_,_,R,_=>decide (R.hi a b≤0)
  | .advance _ _,0,_,_,_,_=>false
  | .advance l r,n+1,k,L,R,rows=>l.check c a b n (k+1) (L.older R) R rows && r.check c a b n (k+1) L (R.older L) rows
  | .cut side l r,n,k,L,R,rows=>
    let v:=if side then L else R
    l.check c a b n k L R (v.signedCut c a b 1::rows) &&
      (decide (0≤v.j) || r.check c a b n k L R (v.signedCut c a b (-1)::rows))
  | .probe p l r,n,k,L,R,rows=>
    let v:=symPath L R p
    l.check c a b n k L R (v.signedCut c a b 1::rows) &&
      (decide (p.length<k ∧ 0≤v.j) || r.check c a b n k L R (v.signedCut c a b (-1)::rows))

theorem history_sound {c a b:ℚ} {θ z M:ℝ} (low:(a:ℝ)≤θ) (high:θ≤b) (zp:0≤z) (mp:0≤M)
    (w:HistoryStep) (n k:ℕ) (L R:SymbolicAncestor) (rows:List Inequality)
    (g:fullHistory c z M n k (L.eval θ) (R.eval θ)) (valid:∀v∈rows,v.holds z M)
    (checked:w.check c a b n k L R rows=true):False:=by
  induction w generalizing n k L R rows with
  | lin i j k'=>exact incompatible_sound checked (holds_index valid i) (holds_index valid j) (holds_index valid k')
  | emptyL=>exact (history_heads g).1.1.not_ge ((eval_bounds L low high).2.trans (by simpa using Rat.cast_le (K:=ℝ) |>.mpr (of_decide_eq_true checked)))
  | emptyR=>exact (history_heads g).2.1.1.not_ge ((eval_bounds R low high).2.trans (by simpa using Rat.cast_le (K:=ℝ) |>.mpr (of_decide_eq_true checked)))
  | advance l r ihl ihr=>
    cases n with
    | zero=>contradiction
    | succ n=>
      obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp checked
      rcases g.2.2.2 with x|y
      · exact ihl n (k+1) (L.older R) R rows (by simpa [eval_older] using x) valid hl
      · exact ihr n (k+1) L (R.older L) rows (by simpa [eval_older] using y) valid hr
  | cut side p m ihp ihm=>
    let v:=if side then L else R
    have good:(v.eval θ).good c z M:=by cases side <;> first | exact (history_heads g).1 | exact (history_heads g).2.1
    obtain ⟨hp,hm⟩:=Bool.and_eq_true_iff.mp checked
    rcases signed_cut_cases low high zp mp good with h|⟨sg,h⟩
    · exact ihp n k L R _ g (by simpa only [List.forall_mem_cons] using And.intro h valid) hp
    · have ok:m.check c a b n k L R (v.signedCut c a b (-1)::rows)=true:=by
        rcases Bool.or_eq_true_iff.mp hm with hj|ok
        · exact (sg.not_ge (of_decide_eq_true hj)).elim
        · exact ok
      exact ihm n k L R _ g (by simpa only [List.forall_mem_cons] using And.intro h valid) ok
  | probe path p m ihp ihm=>
    let v:=symPath L R path
    have raw:=(history_heads g).2.2 path
    rw [←eval_path] at raw
    let E:=(v.eval θ).u^2*(z+v.j*M)-v.h*(v.eval θ).u
    have abs_:(c:ℝ)≤|E|:=raw.1.2
    obtain ⟨hp,hm⟩:=Bool.and_eq_true_iff.mp checked
    by_cases pos:(c:ℝ)≤E
    · have h:=(signed_cut_valid (v:=v) (s:=1) low high zp mp raw.1.1 (by simpa [E] using pos))
      exact ihp n k L R _ g (by simpa only [List.forall_mem_cons] using And.intro h valid) hp
    · have neg:(c:ℝ)≤ -E:=(le_abs.mp abs_).resolve_left pos
      have h:=(signed_cut_valid (v:=v) (s:= -1) low high zp mp raw.1.1 (by simpa [E] using neg))
      have ok:m.check c a b n k L R (v.signedCut c a b (-1)::rows)=true:=by
        rcases Bool.or_eq_true_iff.mp hm with hj|ok
        · obtain ⟨old,sg⟩:=of_decide_eq_true hj
          exact (pos ((raw.2 old).2.2 (by change 0≤(v.j:ℝ);exact_mod_cast sg))).elim
        · exact ok
      exact ihm n k L R _ g (by simpa only [List.forall_mem_cons] using And.intro h valid) ok

inductive HistoryIntervals where
  | node (w:HistoryStep)
  | split (mid:ℚ) (l r:HistoryIntervals)

def HistoryIntervals.check (c:ℚ) (t:ℕ) (p s:Bool) (a b:ℚ):HistoryIntervals→Bool
  | .node w=>w.check c a b 16 1 ⟨1,-1,-1⟩ ⟨0,1,1⟩ (fanTable c t p s a b)
  | .split m l r=>decide (a≤ m ∧ m≤b) && l.check c t p s a m && r.check c t p s m b

theorem full_intervals_sound {c:ℚ} {t:ℕ} {p s:Bool} {θ z M:ℝ} (zp:0≤z) (mp:0≤M)
    (hist:fullHistory c z M 16 1 ((⟨1,-1,-1⟩:SymbolicAncestor).eval θ) ((⟨0,1,1⟩:SymbolicAncestor).eval θ))
    (rows:∀a b:ℚ,0≤(a:ℝ) → (a:ℝ)≤θ → θ≤b → (b:ℝ)≤1 → ∀e∈fanTable c t p s a b,e.holds z M)
    (w:HistoryIntervals) (a b:ℚ) (ap:0≤(a:ℝ)) (low:(a:ℝ)≤θ) (high:θ≤b) (bp:(b:ℝ)≤1)
    (ok:w.check c t p s a b=true):False:=by
  induction w generalizing a b with
  | node proof=>exact history_sound low high zp mp proof 16 1 _ _ _ hist (rows a b ap low high bp) ok
  | split m l r ihl ihr=>
    simp only [HistoryIntervals.check,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases cut:θ≤(m:ℝ)
    · exact ihl _ _ ap low cut ((Rat.cast_le.mpr ok.1.1.2).trans bp) ok.1.2
    · exact ihr _ _ (ap.trans (Rat.cast_le.mpr ok.1.1.1)) (le_of_not_ge cut) high bp ok.2
#print axioms history_sound
#print axioms full_intervals_sound
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

