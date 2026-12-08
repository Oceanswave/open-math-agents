import FirstFanThreshold
namespace MinkowskiSeparation.MixedGrowth.Chords.BirthFan
structure Inequality where
  a:ℚ
  b:ℚ
  d:ℚ
  deriving Inhabited

def Inequality.holds (v:Inequality) (z M:ℝ):Prop:=(v.d:ℝ)≤v.a*z+v.b*M
def crossI (u v:Inequality):ℚ:=u.a*v.b-v.a*u.b
def incompatible (u v w:Inequality):Bool:=
  let A:=crossI v w
  let B:=crossI w u
  let C:=crossI u v
  decide (0≤A ∧ 0≤B ∧ 0≤C ∧ 0<A*u.d+B*v.d+C*w.d)

theorem incompatible_sound {u v w:Inequality} {z M:ℝ} (stop:incompatible u v w=true)
    (U:u.holds z M) (V:v.holds z M) (W:w.holds z M):False:=by
  obtain ⟨a,b,c,d⟩:=of_decide_eq_true stop
  have a':0≤(crossI v w:ℝ):=by exact_mod_cast a
  have b':0≤(crossI w u:ℝ):=by exact_mod_cast b
  have c':0≤(crossI u v:ℝ):=by exact_mod_cast c
  have d':0<(crossI v w:ℝ)*u.d+(crossI w u:ℝ)*v.d+(crossI u v:ℝ)*w.d:=by exact_mod_cast d
  have upper (e:Inequality) (x:ℝ) (xp:0≤x) (h:e.holds z M):(x:ℝ)*e.d≤x*(e.a*z+e.b*M):=mul_le_mul_of_nonneg_left h xp
  have first:=upper u _ a' U
  have second:=upper v _ b' V
  have third:=upper w _ c' W
  simp only [crossI,Rat.cast_sub,Rat.cast_mul] at first second third d'
  linarith only [first,second,third,d']

inductive IntervalCertificate where
  | leaf (i j k:ℕ)
  | split (left right:IntervalCertificate)
  deriving Inhabited

def IntervalCertificate.check (make:ℚ→ℚ→List Inequality) (lo hi:ℚ):IntervalCertificate→Bool
  | .leaf i j k=>
    let table:=make lo hi
    incompatible (table[i]?.getD (⟨0,0,0⟩:Inequality)) (table[j]?.getD (⟨0,0,0⟩:Inequality)) (table[k]?.getD (⟨0,0,0⟩:Inequality))
  | .split p q=>
    let mid:=(lo+hi)/2
    p.check make lo mid && q.check make mid hi

theorem holds_index {rows:List Inequality} {z M:ℝ} (H:∀v∈rows,v.holds z M) (i:ℕ):
    (rows[i]?.getD (⟨0,0,0⟩:Inequality)).holds z M:=by
  by_cases fit:i<rows.length
  · rw [List.getElem?_eq_getElem fit];exact H _ (List.getElem_mem ..)
  · rw [List.getElem?_eq_none (by omega)];change ((0:ℚ):ℝ)≤((0:ℚ):ℝ)*z+((0:ℚ):ℝ)*M
    simp

theorem certificate_sound (tree:IntervalCertificate) (make:ℚ→ℚ→List Inequality) {z M θ:ℝ}
    (sound:∀a b:ℚ,0≤(a:ℝ) → (a:ℝ)≤θ → θ≤b → (b:ℝ)≤1 → ∀e∈make a b,e.holds z M)
    (lo hi:ℚ) (lp:0≤(lo:ℝ)) (low:(lo:ℝ)≤θ) (high:θ≤hi) (hp:(hi:ℝ)≤1) (ok:tree.check make lo hi=true):False:=by
  induction tree generalizing lo hi with
  | leaf i j k=>
    change incompatible ((make lo hi)[i]?.getD (⟨0,0,0⟩:Inequality)) ((make lo hi)[j]?.getD (⟨0,0,0⟩:Inequality)) ((make lo hi)[k]?.getD (⟨0,0,0⟩:Inequality))=true at ok
    have E:=sound lo hi lp low high hp
    exact incompatible_sound ok (holds_index E i) (holds_index E j) (holds_index E k)
  | split left right L R=>
    obtain ⟨p,q⟩:=Bool.and_eq_true_iff.mp ok
    by_cases mid:θ≤(((lo+hi)/2:ℚ):ℝ)
    · exact L _ _ lp low mid (by push_cast;linarith) p
    · exact R _ _ (by push_cast;linarith) (le_of_not_ge mid) high hp q

#print axioms incompatible_sound
#print axioms certificate_sound
end MinkowskiSeparation.MixedGrowth.Chords.BirthFan

