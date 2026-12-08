import OrderedFirstFanData
import RelaxedFanConstraints
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan

structure SymbolicAncestor where
  a:ℚ
  h:ℚ
  j:ℚ

def SymbolicAncestor.older (x y:SymbolicAncestor):SymbolicAncestor:=
  ⟨x.a-y.a,x.h-y.h,2*x.j-y.j⟩
noncomputable def SymbolicAncestor.eval (v:SymbolicAncestor) (θ:ℝ):AncestorVector:=
  ⟨v.a+v.h*θ,v.h,v.j⟩
def SymbolicAncestor.lo (v:SymbolicAncestor) (a b:ℚ):ℚ:=min (v.a+v.h*a) (v.a+v.h*b)
def SymbolicAncestor.hi (v:SymbolicAncestor) (a b:ℚ):ℚ:=max (v.a+v.h*a) (v.a+v.h*b)

theorem eval_older (l r:SymbolicAncestor) (θ:ℝ):
    (l.older r).eval θ=(l.eval θ).older (r.eval θ):=by
  unfold SymbolicAncestor.older SymbolicAncestor.eval AncestorVector.older
  push_cast;congr 1 <;> ring

theorem eval_bounds (v:SymbolicAncestor) {a b:ℚ} {θ:ℝ} (l:(a:ℝ) ≤ θ) (r:θ ≤ b):
    (v.lo a b:ℝ) ≤ (v.eval θ).u ∧ (v.eval θ).u ≤ (v.hi a b:ℝ):=by
  unfold SymbolicAncestor.lo SymbolicAncestor.hi SymbolicAncestor.eval
  push_cast
  by_cases p:0 ≤ (v.h:ℝ)
  · exact ⟨(min_le_left ..).trans (by gcongr),(show (v.a:ℝ)+v.h*θ ≤ v.a+v.h*b by gcongr).trans (le_max_right ..)⟩
  · have n:=le_of_not_ge p
    exact ⟨(min_le_right ..).trans (add_le_add_right (mul_le_mul_of_nonpos_left r n) _),
      (add_le_add_right (mul_le_mul_of_nonpos_left l n) _).trans (le_max_left ..)⟩

def SymbolicAncestor.cuts (v:SymbolicAncestor) (c a b:ℚ):List Inequality:=
  if 0 ≤ v.h ∧ 0 ≤ v.j then [⟨(v.hi a b)^2,(v.hi a b)^2*v.j,c+v.h*v.lo a b⟩] else []

theorem cuts_valid {v:SymbolicAncestor} {c a b:ℚ} {θ z M:ℝ}
    (l:(a:ℝ) ≤ θ) (r:θ ≤ b) (zp:0 ≤ z) (mp:0 ≤ M) (G:(v.eval θ).good c z M):
    ∀e∈v.cuts c a b,e.holds z M:=by
  unfold SymbolicAncestor.cuts
  split
  · rename_i signs
    intro e he
    simp only [List.mem_singleton] at he
    subst e
    obtain ⟨up,_,pos⟩:=G
    have h0:0 ≤ (v.h:ℝ):=by exact_mod_cast signs.1
    have j0:0 ≤ (v.j:ℝ):=by exact_mod_cast signs.2
    have hit:=pos j0
    obtain ⟨low,high⟩:=eval_bounds v l r
    have area:=(pow_le_pow_left₀ up.le high 2)
    have upper:=mul_le_mul_of_nonneg_right area (add_nonneg zp (mul_nonneg j0 mp))
    have lower:=mul_le_mul_of_nonneg_left low h0
    change (c:ℝ) ≤ (v.eval θ).u^2*(z+v.j*M)-v.h*(v.eval θ).u at hit
    unfold Inequality.holds;push_cast
    linarith only [hit,upper,lower]
  · simp

def pastCuts (c a b:ℚ):ℕ→SymbolicAncestor→SymbolicAncestor→List Inequality
  | 0,_,_=>[]
  | n+1,L,R=>
    let X:=L.older R
    let Y:=R.older L
    if X.hi a b ≤ 0 then Y.cuts c a b ++ pastCuts c a b n L Y
    else if Y.hi a b ≤ 0 then X.cuts c a b ++ pastCuts c a b n X R else []

theorem trace_heads {n:ℕ} {c z M:ℝ} {L R:AncestorVector} (T:ancestorTrace c z M n L R):
    L.good c z M ∧ R.good c z M:=by
  cases n with
  | zero=>exact T
  | succ n=>exact ⟨T.1,T.2.1⟩

theorem past_cuts_valid {c a b:ℚ} {θ z M:ℝ} (l:(a:ℝ) ≤ θ) (r:θ ≤ b) (zp:0 ≤ z) (mp:0 ≤ M)
    (n:ℕ) (L R:SymbolicAncestor) (T:ancestorTrace c z M n (L.eval θ) (R.eval θ)):
    ∀e∈pastCuts c a b n L R,e.holds z M:=by
  induction n generalizing L R with
  | zero=>simp [pastCuts]
  | succ n ih=>
    let X:=L.older R
    let Y:=R.older L
    have sides:ancestorTrace c z M n (X.eval θ) (R.eval θ) ∨ ancestorTrace c z M n (L.eval θ) (Y.eval θ):=by
      simpa only [X,Y,eval_older] using T.2.2
    have impossible (v:SymbolicAncestor) (h:v.hi a b ≤ 0) (g:(v.eval θ).good c z M):False:=
      g.1.not_ge ((eval_bounds v l r).2.trans (by exact_mod_cast h))
    change ∀e∈(if X.hi a b ≤ 0 then _ else if Y.hi a b ≤ 0 then _ else []),_
    split
    · rename_i tiny
      rcases sides with no|yes
      · exact (impossible X tiny (trace_heads no).1).elim
      · intro e mem
        rcases List.mem_append.mp mem with h|h
        · exact cuts_valid l r zp mp (trace_heads yes).2 e h
        · exact ih L Y yes e h
    · split
      · rename_i tiny
        rcases sides with yes|no
        · intro e mem
          rcases List.mem_append.mp mem with h|h
          · exact cuts_valid l r zp mp (trace_heads yes).1 e h
          · exact ih X R yes e h
        · exact (impossible Y tiny (trace_heads no).2).elim
      · simp

#print axioms past_cuts_valid
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

