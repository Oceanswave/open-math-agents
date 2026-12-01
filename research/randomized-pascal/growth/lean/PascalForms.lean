import PascalCone

namespace PascalForms
open PascalCone

structure Form where
  linear : IVec
  terms : List Term

noncomputable def eval (f : Form) (x : RVec) := value f.linear x + termsValue f.terms x

def plus (a b : IVec) : IVec := fun k => a k+b k
def times (c : ℤ) (v : IVec) : IVec := fun k => c*v k
def zero : IVec := fun _ => 0

theorem eval_plus (a b : IVec) (x : RVec) : value (plus a b) x = value a x + value b x := by
  simp [value,plus,add_mul,Finset.sum_add_distrib]

theorem eval_times (c : ℤ) (v : IVec) (x : RVec) : value (times c v) x = (c:ℝ)*value v x := by
  simp [value,times,Finset.mul_sum,mul_assoc]

theorem eval_nonneg (a : IVec) (x : RVec) (ha : ∀ j, 0 ≤ a j) (hx : ∀ j, 0 ≤ x j) :
    0 ≤ value a x := Finset.sum_nonneg (fun j _ => mul_nonneg (by exact_mod_cast ha j) (hx j))

theorem eval_nonpos (a : IVec) (x : RVec) (ha : ∀ j, a j ≤ 0) (hx : ∀ j, 0 ≤ x j) :
    value a x ≤ 0 := Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast ha j) (hx j))

def formAdd (f g : Form) : Form := ⟨plus f.linear g.linear, f.terms ++ g.terms⟩
def formScale (c : ℤ) (f : Form) : Form :=
  ⟨times c f.linear, f.terms.map fun (w,v) => (c*w,v)⟩

theorem eval_add (f g : Form) (x : RVec) : eval (formAdd f g) x = eval f x + eval g x := by
  simp [eval,formAdd,eval_plus,termsValue]
  ring

theorem eval_scale (c : ℤ) (f : Form) (x : RVec) : eval (formScale c f) x = (c:ℝ)*eval f x := by
  have h (fs : List Term) :
      termsValue (fs.map (fun a => (c*a.1,a.2))) x = (c:ℝ)*termsValue fs x := by
    induction fs with
    | nil => simp [termsValue]
    | cons f fs ih =>
      simp only [List.map_cons,termsValue,List.sum_cons,Int.cast_mul] at ih ⊢
      rw [ih]
      ring
  simp only [eval,formScale,eval_times,mul_add]
  congr 1
  exact h f.terms

/-- Explain each absolute form either by its sign on the orthant or by a signed
    integer multiple of a member of the reduced list. -/
inductive Source where
  | positive | negative | multiple (index : Nat) (factor : ℤ)

def routes (raw : List Term) (norms : Array IVec) (wires : List Source) :
    Option (IVec × List (Nat × ℤ)) :=
  match raw,wires with
  | [],[] => some (zero,[])
  | (w,v)::rs,wire::ws => do
    let (lin,out) ← routes rs norms ws
    match wire with
    | .positive =>
      if ∀ j, 0 ≤ v j then some (plus (times w v) lin,out) else none
    | .negative =>
      if ∀ j, v j ≤ 0 then some (plus (times (-w) v) lin,out) else none
    | .multiple i m =>
      if i < norms.size ∧ ∀ j, v j=m*(norms[i]?.getD zero) j then
        some (lin,(i,w*|m|)::out)
      else none
  | _,_ => none

noncomputable def routed (ns : Array IVec) (ls : List (Nat × ℤ)) (x : RVec) : ℝ :=
  (ls.map fun (i,w) => (w:ℝ)*|value (ns[i]?.getD zero) x|).sum

theorem routes_sound (raw : List Term) (norms : Array IVec) (wires : List Source)
    (lin : IVec) (ls : List (Nat × ℤ)) (hr : routes raw norms wires = some (lin,ls))
    (x : RVec) (hx : ∀ j, 0 ≤ x j) :
    termsValue raw x = value lin x + routed norms ls x := by
  induction raw generalizing wires lin ls with
  | nil =>
    cases wires <;> simp [routes] at hr
    obtain ⟨rfl,rfl⟩ := hr
    simp [termsValue,routed,value,zero]
  | cons f rs ih =>
    obtain ⟨w,v⟩ := f
    cases wires with
    | nil => simp [routes] at hr
    | cons wire ws =>
      cases hh : routes rs norms ws with
      | none => simp [routes,hh] at hr
      | some pair =>
        obtain ⟨l,y⟩ := pair
        have eq := ih ws l y hh
        cases wire with
        | positive =>
          by_cases hsign : ∀ j, 0 ≤ v j
          · simp [routes,hh,hsign] at hr
            obtain ⟨rfl,rfl⟩ := hr
            simp only [termsValue,List.map_cons,List.sum_cons] at eq ⊢
            rw [eq,eval_plus,eval_times,abs_of_nonneg (eval_nonneg v x hsign hx)]
            ring
          · simp [routes,hh,hsign] at hr
        | negative =>
          by_cases hsign : ∀ j, v j ≤ 0
          · simp [routes,hh,hsign] at hr
            obtain ⟨rfl,rfl⟩ := hr
            simp only [termsValue,List.map_cons,List.sum_cons] at eq ⊢
            rw [eq,eval_plus,eval_times,abs_of_nonpos (eval_nonpos v x hsign hx)]
            push_cast
            ring
          · simp [routes,hh,hsign] at hr
        | multiple i m =>
          by_cases hv : i < norms.size ∧ ∀ j, v j=m*(norms[i]?.getD zero) j
          · simp [routes,hh,hv] at hr
            obtain ⟨rfl,rfl⟩ := hr
            have ev : v = times m (norms[i]?.getD zero) := funext hv.2
            simp only [termsValue,List.map_cons,List.sum_cons] at eq ⊢
            rw [eq,ev,eval_times,abs_mul]
            simp only [routed,List.map_cons,List.sum_cons,Int.cast_mul,Int.cast_abs]
            ring
          · simp [routes,hh,hv] at hr


def coefficient (i : ℕ) (ls : List (Nat × ℤ)) : ℤ :=
  (ls.map fun term => if term.1=i then term.2 else 0).sum

def packed (ns : Array IVec) (ls : List (Nat × ℤ)) : List Term :=
  List.ofFn fun (i : Fin ns.size) => (coefficient i ls, ns[i.val])

theorem aggregate (ns : Array IVec) (ls : List (Nat × ℤ)) (x : RVec) :
    routed ns ls x = termsValue (packed ns ls) x := by
  have expand : termsValue (packed ns ls) x =
      ∑ i : Fin ns.size, (coefficient i ls:ℝ)*|value (ns[i.val]) x| := by
    simp [termsValue,packed,List.map_ofFn,Function.comp_def,Fin.sum_ofFn]
  rw [expand]
  clear expand
  induction ls with
  | nil => simp [routed,coefficient]
  | cons head tail ih =>
    rcases head with ⟨k,w⟩
    have hh (i : Fin ns.size) : coefficient i ((k,w)::tail) =
        (if k=i.val then w else 0) + coefficient i tail := by simp [coefficient]
    simp only [routed,List.map_cons,List.sum_cons] at ih ⊢
    simp only [hh,Int.cast_add,add_mul,Finset.sum_add_distrib,← ih,add_left_inj]
    by_cases hk : k < ns.size
    · let j : Fin ns.size := ⟨k,hk⟩
      rw [Finset.sum_eq_single j]
      · simp [j,hk]
      · intro i _ hij
        have hne : k ≠ i.val := by intro h; exact hij (Fin.ext h.symm)
        simp [hne]
      · simp
    · have hn : ∀ i : Fin ns.size, k ≠ i.val := by intro i he; exact hk (he ▸ i.isLt)
      simp [hk,hn,value,zero]

def clean (fs : List Term) := fs.filter fun f => f.1 ≠ 0

theorem clean_eval (fs : List Term) (x : RVec) : termsValue (clean fs) x = termsValue fs x := by
  induction fs with
  | nil => rfl
  | cons f rest ih =>
    rcases f with ⟨w,h⟩
    by_cases hw : w=0
    · subst w; simpa [clean,termsValue] using ih
    · simp [clean,hw,termsValue] at ih ⊢
      exact ih

def sameTerms (a b : List Term) : Bool :=
  match a,b with
  | [],[] => true
  | (w,v)::l,(c,h)::r => decide (w=c ∧ ∀ j, v j=h j) && sameTerms l r
  | _,_ => false

theorem same_sound (a b : List Term) (h : sameTerms a b = true) : a=b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [sameTerms]
  | cons f xs ih =>
    cases b with
    | nil => simp [sameTerms] at h
    | cons g ys =>
      cases f; cases g
      simp only [sameTerms,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨rfl,h⟩,tail⟩ := h
      rw [funext h,ih _ tail]

def compresses (raw target : Form) (ns : Array IVec) (wires : List Source) : Bool :=
  match routes raw.terms ns wires with
  | none => false
  | some (lin,ls) => decide (∀ k, plus raw.linear lin k = target.linear k) &&
      sameTerms (clean (packed ns ls)) target.terms

theorem compresses_sound (raw target : Form) (ns : Array IVec) (wires : List Source)
    (ok : compresses raw target ns wires = true) (x : RVec) (hx : ∀ j, 0 ≤ x j) :
    eval raw x = eval target x := by
  cases h : routes raw.terms ns wires with
  | none => simp [compresses,h] at ok
  | some pair =>
    obtain ⟨l,y⟩ := pair
    simp only [compresses,h,Bool.and_eq_true,decide_eq_true_eq] at ok
    have hl := funext ok.1
    have hterms := same_sound _ _ ok.2
    unfold eval
    rw [routes_sound _ _ _ _ _ h x hx,aggregate,← clean_eval (packed ns y),hterms,
      ← add_assoc,← eval_plus,hl]

end PascalForms
