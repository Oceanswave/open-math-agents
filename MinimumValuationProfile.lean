import QuarticValuationCRT
open private PowerfulEuclid.EqualityCase.prime73993169 PowerfulEuclid.EqualityCase.prime338837713 from MinimumRepresentation
namespace PowerfulEuclid.EqualityCase

def depthIs (p e x y:ℕ):Prop:=p^e∣x^4+y^4 ∧ ¬p^(e+1)∣x^4+y^4

def depthEquiv (p e:ℕ):Census (p^(e+1)) (depthIs p e) ≃ ExactQuartic p e where
  toFun z:=⟨⟨z.val,z.2.1⟩,z.2.2⟩
  invFun z:=⟨z.val.val,z.val.2,z.2⟩
  left_inv _:=rfl
  right_inv _:=rfl

theorem depth_stable (p e:ℕ):Stable (p^(e+1)) (depthIs p e):=by
  intro x y u v xmod ymod
  have h:=(xmod.pow 4).add (ymod.pow 4)
  exact and_congr (h.dvd_iff (pow_dvd_pow p (by omega))) (not_congr (h.dvd_iff (dvd_refl _)))

theorem stable_and {m n:ℕ} {P Q:ℕ→ℕ→Prop} (a:Stable m P) (b:Stable n Q):
    Stable (m*n) (fun x y=>P x y ∧ Q x y):=by
  intro x y u v hx hy
  exact and_congr (a (hx.of_mul_right _) (hy.of_mul_right _)) (b (hx.of_mul_left _) (hy.of_mul_left _))

theorem local_depth_count {p:ℕ} (prime:p.Prime) (e:ℕ):
    Nat.card (Census (p^(e+1)) (depthIs p e))=p^2*allNumber p e-allNumber p (e+1):=by
  rw [Nat.card_congr (depthEquiv p e),exact_quartic_count prime]

def profileModulus:ℕ:=17^4*73993169^3*338837713^3
def profile (x y:ℕ):Prop:=(depthIs 17 3 x y ∧ depthIs 73993169 2 x y) ∧ depthIs 338837713 2 x y

theorem minimum_profile_count:Nat.card (Census profileModulus profile)=31805349150429329388437364140077993771780340053886402314586954324212973568:=by
  have c1:Nat.Coprime (17^(3+1)) (73993169^(2+1)):=by decide +kernel
  have c2:Nat.Coprime (17^(3+1)*73993169^(2+1)) (338837713^(2+1)):=by decide +kernel
  unfold profileModulus profile
  rw [census_mul (by decide) (by decide) c2 (stable_and (depth_stable 17 3) (depth_stable 73993169 2)) (depth_stable 338837713 2),
    census_mul (by decide) (by decide) c1 (depth_stable 17 3) (depth_stable 73993169 2),
    local_depth_count (by decide : Nat.Prime 17) 3,local_depth_count PowerfulEuclid.EqualityCase.prime73993169 2,
    local_depth_count PowerfulEuclid.EqualityCase.prime338837713 2]
  decide +kernel

theorem represented_minimum_profile {x y:ℕ} (hit:x^4+y^4=minimum):profile x y:=by
  unfold profile depthIs
  rw [hit]
  decide +kernel
#print axioms local_depth_count
#print axioms minimum_profile_count
#print axioms represented_minimum_profile
end PowerfulEuclid.EqualityCase

