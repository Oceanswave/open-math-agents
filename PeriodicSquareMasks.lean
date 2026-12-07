import PrimitiveSquare
namespace PowerfulEuclid.Cube.Primitive.Masks

def pack (test : ℕ→Bool) : ℕ→ℕ
  | 0=>0
  | t+1=>pack test t ||| (if test t then 1<<<t else 0)

theorem pack_bit {test : ℕ→Bool} {p i : ℕ} (lt : i<p) (yes : test i=true) :
    (pack test p).testBit i=true := by
  induction p with
  | zero=>omega
  | succ p ih=>
    rw [pack,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : i=p
    · right
      subst i
      simp [yes]
    · exact Or.inl (ih (by omega))

def repeatMask (p seed : ℕ) : ℕ→ℕ
  | 0=>seed
  | t+1=>let a:=repeatMask p seed t; a ||| (a<<<(p*2^t))

theorem repeat_bit {p seed t i : ℕ} (size : i < p*2^t) (yes : seed.testBit (i%p)=true) :
    (repeatMask p seed t).testBit i=true := by
  induction t generalizing i with
  | zero=>simpa [repeatMask,Nat.mod_eq_of_lt (by simpa using size : i<p)] using yes
  | succ t ih=>
    rw [repeatMask,Nat.testBit_or,Bool.or_eq_true]
    rw [pow_succ,←Nat.mul_assoc] at size
    by_cases lt : i<p*2^t
    · exact Or.inl (ih lt yes)
    · right
      rw [Nat.testBit_shiftLeft,decide_eq_true (by omega : i≥p*2^t),Bool.true_and]
      apply ih (by omega)
      have id : i-p*2^t+p*2^t=i:=by omega
      have mod : (i-p*2^t)%p=i%p := by
        simpa only [Nat.add_mul_mod_self_left] using congrArg (fun x=>x%p) id
      rwa [mod]

def scan (test : ℕ→Bool) : ℕ→ℕ→ℕ→Bool
  | 0,offset,x=> x != 0 && test offset
  | t+1,offset,x=>
    if x=0 then false else
      let width:=2^t
      scan test t offset (x%2^width) || scan test t (offset+width) (x>>>width)

theorem scan_hit {test : ℕ→Bool} {t offset x i : ℕ} (allowed : x.testBit i=true)
    (lt : i<2^t) (yes : test (offset+i)=true) : scan test t offset x=true := by
  induction t generalizing offset x i with
  | zero=>
    have nz : x≠0:=by rintro rfl;simp at allowed
    have z : i=0:=by simpa using lt
    simp [scan,nz,z] at *
    exact yes
  | succ t ih=>
    have nz : x≠0:=by rintro rfl;simp at allowed
    simp only [scan,if_neg nz,Bool.or_eq_true]
    rw [pow_succ] at lt
    by_cases low : i<2^t
    · left
      exact ih (by simpa [Nat.testBit_mod_two_pow,low] using allowed) low yes
    · right
      have rel : 2^t+(i-2^t)=i:=by omega
      have bit : (x>>>2^t).testBit (i-2^t)=true:=by simpa [Nat.testBit_shiftRight,rel] using allowed
      have hit : test (offset+2^t+(i-2^t))=true:=by rwa [Nat.add_assoc,rel]
      exact ih bit (by omega) hit
end PowerfulEuclid.Cube.Primitive.Masks
