import OrbitDenominators
import SeparationMesh
namespace MinkowskiSeparation.Stern
open MinkowskiLocalSlopes.Mesh

/-- Coefficients of a rank in the Farey basis formed by its enclosing edge. -/
def coefficients : ℕ → ℕ → ℕ × ℕ
  | 0,j=>if j=0 then (1,0) else (0,1)
  | n+1,j=>if j%2=0 then coefficients n (j/2) else add (coefficients n (j/2)) (coefficients n (j/2+1))

theorem even_coeff (n j : ℕ) : coefficients (n+1) (2*j)=coefficients n j:=by simp [coefficients]
theorem odd_coeff (n j : ℕ) : coefficients (n+1) (2*j+1)=add (coefficients n j) (coefficients n (j+1)):=by
  have div : (2*j+1)/2=j:=by omega
  simp [coefficients,div,Nat.add_mod]

def combine (u v w : Frac) : Frac := (w.1*u.1+w.2*v.1,w.1*u.2+w.2*v.2)

theorem combine_add (u v w e : Frac) :
    combine u v (add w e)=add (combine u v w) (combine u v e) := by
  simp only [combine,add,Prod.mk.injEq];constructor <;> ring

theorem interpolate (n i k j : ℕ) (fit : j ≤ 2^k) :
    vertex (n+k) (2^k*i+j)=combine (vertex n i) (vertex n (i+1)) (coefficients k j) := by
  induction k generalizing j with
  | zero=>
    have h:j=0 ∨ j=1:=by simpa using (Nat.le_one_iff_eq_zero_or_eq_one.mp (by simpa using fit : j≤1))
    rcases h with rfl|rfl <;> simp [coefficients,combine]
  | succ k ih=>
    let t:=j/2
    have cap:t≤2^k:=by dsimp [t];rw [pow_succ] at fit;omega
    rcases Nat.mod_two_eq_zero_or_one j with even|odd
    · have e:j=2*t:=by dsimp [t];omega
      have a:2^(k+1)*i+j=2*(2^k*i+t):=by rw [e,pow_succ];ring
      rw [a,show n+(k+1)=n+k+1 by omega,even_vertex,ih t cap,e,even_coeff]
    · have e:j=2*t+1:=by dsimp [t];omega
      have b:t+1≤2^k:=by rw [e,pow_succ] at fit;omega
      have a:2^(k+1)*i+j=2*(2^k*i+t)+1:=by rw [e,pow_succ];ring
      rw [a,show n+(k+1)=n+k+1 by omega,odd_vertex,ih t cap,
        show 2^k*i+t+1=2^k*i+(t+1) by omega,ih (t+1) b,e,odd_coeff,combine_add]

theorem coeff_root (k j : ℕ) (fit : j ≤ 2^k) :
    (vertex k j).1=(coefficients k j).2 ∧ (vertex k j).2=(coefficients k j).1+(coefficients k j).2 := by
  have e:=interpolate 0 0 k j fit
  simpa [vertex,combine] using (show (vertex (0+k) (2^k*0+j)).1=
      (combine (vertex 0 0) (vertex 0 (0+1)) (coefficients k j)).1 ∧
      (vertex (0+k) (2^k*0+j)).2=(combine (vertex 0 0) (vertex 0 (0+1)) (coefficients k j)).2 from
      ⟨congrArg Prod.fst e,congrArg Prod.snd e⟩)

def det (u v : Frac) : ℤ:=(u.2:ℤ)*v.1-u.1*v.2

theorem basis_dets (n i k j : ℕ) (fit : i < 2^n) (sz : j ≤ 2^k) :
    let w:=vertex (n+k) (2^k*i+j)
    det (vertex n i) w=(coefficients k j).2 ∧ det w (vertex n (i+1))=(coefficients k j).1 := by
  dsimp only
  rw [interpolate n i k j sz]
  have e:=oriented n i fit
  let u:=vertex n i
  let v:=vertex n (i+1)
  let a:=(coefficients k j).1
  let b:=(coefficients k j).2
  change u.2*v.1=u.1*v.2+1 at e
  have h:(u.2:ℤ)*v.1-u.1*v.2=1:=by exact sub_eq_iff_eq_add.mpr (by exact_mod_cast (show u.2*v.1=1+u.1*v.2 by omega))
  change det u (combine u v (a,b))=b ∧ det (combine u v (a,b)) v=a
  unfold det combine;push_cast
  constructor
  · linear_combination (b:ℤ)*h
  · linear_combination (a:ℤ)*h

theorem coefficient_bound (k j : ℕ) (fit : j ≤ 2^k) :
    (coefficients k j).1 ≤ Nat.fib (k+2) ∧ (coefficients k j).2 ≤ Nat.fib (k+2) := by
  have h:=(coeff_root k j fit).2
  have b:=(Orbit.fib_mesh k j).1
  omega

#print axioms interpolate
#print axioms basis_dets
#print axioms coefficient_bound
end MinkowskiSeparation.Stern

