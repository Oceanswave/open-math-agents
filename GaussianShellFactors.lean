import GaussianNormShells
import Mathlib.NumberTheory.Zsqrtd.QuadraticReciprocity
namespace PowerfulEuclid.CoefficientGrowth.GaussianShells
open Finset

theorem prime_of_norm {α:GaussianInt} {p:ℕ} (hp:p.Prime) (h:α.norm=p):Prime α:=by
  apply irreducible_iff_prime.mp
  refine ⟨?_,?_⟩
  · intro unit
    have eq:α.norm=1:=(Zsqrtd.norm_eq_one_iff' (by decide) _).mpr unit
    have two:=hp.two_le
    omega
  · intro a b E
    have prod:a.norm.natAbs*b.norm.natAbs=p:=by
      rw [←Int.natAbs_mul,←Zsqrtd.norm_mul,←E,h];simp
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs,prod.symm⟩ with small|large
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp small)
    · rw [large] at prod
      have one:b.norm.natAbs=1:=by simpa using Nat.eq_of_mul_eq_mul_left hp.pos (show p*b.norm.natAbs=p*1 by simpa using prod)
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp one)

noncomputable def scaled (α:GaussianInt) (s:Finset GaussianInt):Finset GaussianInt:=s.image (α*·)

theorem mem_scaled_shell {α z:GaussianInt} {q n:ℕ} (Q:0<q) (H:α∈shell q):
    z∈scaled α (shell n) ↔ z∈shell (q*n) ∧ α∣z:=by
  obtain ⟨A,U⟩:=mem_shell.mp H
  constructor
  · rintro mem
    obtain ⟨v,V,rfl⟩:=mem_image.mp mem
    obtain ⟨E,F⟩:=mem_shell.mp V
    exact ⟨mem_shell.mpr ⟨by rw [Zsqrtd.norm_mul,A,E,Nat.cast_mul],(normalized_mul_iff U v).mpr F⟩,dvd_mul_right _ _⟩
  · rintro ⟨hit,v,rfl⟩
    obtain ⟨E,F⟩:=mem_shell.mp hit
    rw [Zsqrtd.norm_mul,A,Nat.cast_mul] at E
    have nz:(q:ℤ)≠0:=by exact_mod_cast Q.ne'
    exact mem_image.mpr ⟨v,mem_shell.mpr ⟨mul_left_cancel₀ nz E,(normalized_mul_iff U v).mp F⟩,rfl⟩

theorem star_mem_shell {α:GaussianInt} {n:ℕ} : star α∈shell n ↔ α∈shell n:=by
  simp only [mem_shell,Zsqrtd.norm_conj,normalized_star]

theorem product_star {α:GaussianInt} {n:ℕ} (H:α∈shell n):α*star α=(n:GaussianInt):=by
  rw [←Zsqrtd.norm_eq_mul_conj,(mem_shell.mp H).1];simp

theorem split_shell_union {α:GaussianInt} {p:ℕ} (hp:p.Prime) (H:α∈shell p) (n:ℕ):
    shell (p*n)=scaled α (shell n) ∪ scaled (star α) (shell n):=by
  ext z
  rw [mem_union,mem_scaled_shell hp.pos H,mem_scaled_shell hp.pos (star_mem_shell.mpr H)]
  constructor
  · intro Z
    have D:α∣(p:GaussianInt):=⟨_,(product_star H).symm⟩
    have d:(p:GaussianInt)∣z*star z:=by rw [product_star Z,Nat.cast_mul];exact dvd_mul_right _ _
    rcases (prime_of_norm hp (mem_shell.mp H).1).dvd_or_dvd (D.trans d) with dz|ds
    · exact Or.inl ⟨Z,dz⟩
    · obtain ⟨v,E⟩:=ds
      exact Or.inr ⟨Z,star v,by simpa [mul_comm] using congrArg star E⟩
  · rintro (⟨Z,_⟩|⟨Z,_⟩) <;> exact Z

theorem star_not_dvd {α:GaussianInt} {p:ℕ} (hp:p.Prime) (H:α∈shell p) (im:α.im≠0):¬α∣star α:=by
  rintro ⟨v,V⟩
  have U:=star_mem_shell.mpr H
  have Hit:star α∈shell (p*1):=by simpa using U
  have I:star α∈scaled α (shell 1):=(mem_scaled_shell hp.pos H).mpr ⟨Hit,⟨v,V⟩⟩
  rw [shell_unit] at I
  obtain ⟨w,W,eq⟩:=mem_image.mp I
  have one:=mem_singleton.mp W
  rw [one,mul_one] at eq
  have same:=congrArg Zsqrtd.im eq
  change α.im= -α.im at same
  omega

theorem split_intersection_factor {α z:GaussianInt} {p:ℕ} (hp:p.Prime) (H:α∈shell p) (im:α.im≠0):
    (α∣z ∧ star α∣z) ↔ (p:GaussianInt)∣z:=by
  constructor
  · rintro ⟨A,v,rfl⟩
    obtain d|⟨w,W⟩:=(prime_of_norm hp (mem_shell.mp H).1).dvd_or_dvd A
    · exact (star_not_dvd hp H im d).elim
    · exact ⟨w,by rw [W,←product_star H];ring⟩
  · rintro ⟨w,rfl⟩
    rw [←product_star H]
    exact ⟨⟨star α*w,by ring⟩,⟨α*w,by ring⟩⟩

#print axioms split_shell_union
#print axioms split_intersection_factor
end PowerfulEuclid.CoefficientGrowth.GaussianShells
