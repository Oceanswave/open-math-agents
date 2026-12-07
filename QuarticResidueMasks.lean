import PeriodicSquareMasks
namespace PowerfulEuclid.Cube.Primitive.Masks

def res (p : ℕ) (z : ℤ) := (z%(p:ℤ)).toNat

theorem res_mod {p : ℕ} (hp : 0<p) (z : ℤ) : (res p z:ℤ) ≡ z [ZMOD (p:ℤ)] := by
  have nz : (p:ℤ)≠0:=by exact_mod_cast hp.ne'
  simp [res,Int.toNat_of_nonneg (Int.emod_nonneg _ nz),Int.ModEq]

theorem res_lt {p : ℕ} (hp : 0<p) (z : ℤ) : res p z<p := by
  have h : (0:ℤ)<p:=by exact_mod_cast hp
  have lt:=Int.emod_lt_of_pos z h
  dsimp [res];omega

def squares (p D : ℕ) : ℕ→ℕ
  | 0=>0
  | k+1=>squares p D k ||| (1<<<((D^3*k^2)%p))

theorem squares_bit {p D k n : ℕ} (le : k<n) : (squares p D n).testBit ((D^3*k^2)%p)=true := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [squares,Nat.testBit_or,Bool.or_eq_true]
    by_cases eq : k=n
    · subst k;right;simp
    · left;apply ih;omega

def form (f : Frame) (m n : ℤ) := (m*f.a+n*f.b)^4+(m*f.u-n*f.v)^4

theorem form_congr {p : ℕ} (f : Frame) {m n m' n' : ℤ}
    (a : m≡m' [ZMOD (p:ℤ)]) (b : n≡n' [ZMOD (p:ℤ)]) : form f m n ≡ form f m' n' [ZMOD (p:ℤ)] :=
  (((a.mul_right _).add (b.mul_right _)).pow 4).add (((a.mul_right _).sub (b.mul_right _)).pow 4)

def table (D p : ℕ) (f : Frame) : Array ℕ :=
  let sq:=squares p D p
  Array.ofFn fun n : Fin p=>pack (fun m=>sq.testBit (res p (form f m n.val))) p

theorem residue_bit {D p k : ℕ} {f : Frame} {m n : ℤ} (hp : 0<p)
    (eq : form f m n=(D:ℤ)^3*(k:ℤ)^2) :
    ((table D p f)[res p n]!).testBit (res p m)=true := by
  have hi:=res_lt hp n
  rw [getElem!_pos (table D p f) (res p n) (by simpa [table] using hi : res p n < (table D p f).size)]
  simp only [table,Array.getElem_ofFn]
  apply pack_bit (res_lt hp m)
  have congr:=form_congr f (res_mod hp m) (res_mod hp n)
  have e : res p (form f (res p m) (res p n))=(D^3*(k%p)^2)%p := by
    apply Int.ofNat_inj.mp
    rw [res,Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hp.ne' : (p:ℤ)≠0))]
    rw [congr.eq,eq]
    push_cast
    exact ((Int.ModEq.rfl (a:=(D:ℤ)^3)).mul ((show (k:ℤ)≡(k:ℤ)%(p:ℤ) [ZMOD (p:ℤ)] by simp [Int.ModEq]).pow 2)).eq
  rw [e]
  exact squares_bit (Nat.mod_lt _ hp)

#print axioms residue_bit
end PowerfulEuclid.Cube.Primitive.Masks
