import SignedAncestorCuts
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

inductive WalkCertificate where
  | lin (i j k:ℕ)
  | emptyL | emptyR
  | advance (l r:WalkCertificate)
  | cut (left:Bool) (pos neg:WalkCertificate)
  deriving Inhabited

def WalkCertificate.check (c a b:ℚ) : WalkCertificate→ℕ→SymbolicAncestor→SymbolicAncestor→List Inequality→Bool
  | .lin i j k,_,_,_,rows=>incompatible (rows[i]?.getD ⟨0,0,0⟩) (rows[j]?.getD ⟨0,0,0⟩) (rows[k]?.getD ⟨0,0,0⟩)
  | .emptyL,_,L,_,_=>decide (L.hi a b≤0)
  | .emptyR,_,_,R,_=>decide (R.hi a b≤0)
  | .advance _ _,0,_,_,_=>false
  | .advance l r,n+1,L,R,rows=>l.check c a b n (L.older R) R rows && r.check c a b n L (R.older L) rows
  | .cut left p m,n,L,R,rows=>
    let v:=if left then L else R
    p.check c a b n L R (v.signedCut c a b 1::rows) &&
      (decide (0≤v.j) || m.check c a b n L R (v.signedCut c a b (-1)::rows))

theorem walk_sound {c a b:ℚ} {θ z M:ℝ} (low:(a:ℝ)≤θ) (high:θ≤b) (zp:0≤z) (mp:0≤M)
    (w:WalkCertificate) (n:ℕ) (L R:SymbolicAncestor) (rows:List Inequality)
    (g:ancestorTrace c z M n (L.eval θ) (R.eval θ)) (valid:∀v∈rows,v.holds z M)
    (checked:w.check c a b n L R rows=true):False:=by
  induction w generalizing n L R rows with
  | lin i j k=>exact incompatible_sound checked (holds_index valid i) (holds_index valid j) (holds_index valid k)
  | emptyL=>
    have up:0<(L.eval θ).u:=(trace_heads g).1.1
    have bad:L.hi a b≤0:=of_decide_eq_true checked
    exact up.not_ge ((eval_bounds L low high).2.trans (by exact_mod_cast bad))
  | emptyR=>
    have up:0<(R.eval θ).u:=(trace_heads g).2.1
    have bad:R.hi a b≤0:=of_decide_eq_true checked
    exact up.not_ge ((eval_bounds R low high).2.trans (by exact_mod_cast bad))
  | advance l r ihl ihr=>
    cases n with
    | zero=>contradiction
    | succ n=>
      obtain ⟨hl,hr⟩:=Bool.and_eq_true_iff.mp checked
      rcases g.2.2 with x|y
      · exact ihl n (L.older R) R rows (by simpa [eval_older] using x) valid hl
      · exact ihr n L (R.older L) rows (by simpa [eval_older] using y) valid hr
  | cut left p m ihp ihm=>
    let v:=if left then L else R
    have good:(v.eval θ).good c z M:=by cases left <;> first | exact (trace_heads g).1 | exact (trace_heads g).2
    obtain ⟨hp,hm⟩:=Bool.and_eq_true_iff.mp checked
    rcases signed_cut_cases low high zp mp good with h|⟨sg,h⟩
    · apply ihp n L R (v.signedCut c a b 1::rows) g _ hp
      simpa [List.forall_mem_cons] using And.intro h valid
    · have ok:m.check c a b n L R (v.signedCut c a b (-1)::rows)=true:=by
        rcases Bool.or_eq_true_iff.mp hm with hj|ok
        · exact (sg.not_ge (of_decide_eq_true hj)).elim
        · exact ok
      apply ihm n L R (v.signedCut c a b (-1)::rows) g _ ok
      simpa [List.forall_mem_cons] using And.intro h valid

inductive WalkIntervals where
  | node (proof:WalkCertificate)
  | split (left right:WalkIntervals)
  deriving Inhabited

def WalkIntervals.check (c:ℚ) (t:ℕ) (p s:Bool) (a b:ℚ):WalkIntervals→Bool
  | .node proof=>proof.check c a b 16 ⟨1,-1,-1⟩ ⟨0,1,1⟩ (fanTable c t p s a b)
  | .split l r=>l.check c t p s a ((a+b)/2) && r.check c t p s ((a+b)/2) b

theorem walk_intervals_sound {c:ℚ} {t:ℕ} {p s:Bool} {θ z M:ℝ} (zp:0≤z) (mp:0≤M)
    (past:ancestorTrace c z M 16 ((⟨1,-1,-1⟩:SymbolicAncestor).eval θ) ((⟨0,1,1⟩:SymbolicAncestor).eval θ))
    (rows:∀a b:ℚ,0≤(a:ℝ) → (a:ℝ)≤θ → θ≤b → (b:ℝ)≤1 → ∀e∈fanTable c t p s a b,e.holds z M)
    (w:WalkIntervals) (a b:ℚ) (ap:0≤(a:ℝ)) (low:(a:ℝ)≤θ) (high:θ≤b) (bp:(b:ℝ)≤1)
    (ok:w.check c t p s a b=true):False:=by
  induction w generalizing a b with
  | node proof=>exact walk_sound low high zp mp proof 16 _ _ _ past (rows a b ap low high bp) ok
  | split l r ihl ihr=>
    obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp ok
    by_cases mid:θ≤(((a+b)/2:ℚ):ℝ)
    · exact ihl _ _ ap low mid (by push_cast;linarith) u
    · exact ihr _ _ (by push_cast;linarith) (le_of_not_ge mid) high bp v

#print axioms walk_sound
#print axioms walk_intervals_sound
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan
