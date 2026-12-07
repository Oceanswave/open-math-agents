import PrimeProduct
namespace PowerfulEuclid.Cube.Sieve
def smallP : ℕ := 0x5c378b6f54db237c1cc756f343802cbe7523ad4f422e92dda113ec09a93c8e898190ea15e61b885ec735208f4aeb6089ba0d19bdb5b54cb435c9a379fd48dd477aada6a877d2952d94301d8db3c6d0771b8edda464b937feec22189f3231f6cebda913b57ef90457a41fca6c47b50ba7164833200df634badbfd198632f4896bdb68e9b80e6d224794022c73d83829e48b3c9302f9e6c6b7c97a02b64cccd776d540f91472f0f8cac20060ee605ba91b0b6fbc2c66a4ac8a8fa69da452a07a2f3cde0cf3a6387c57c18942a9750704669a39c7f10a33b5df177fd67edae4cd253a971f88530b1f3d306e3d2aa5b180e0d822bc1184efb95c506c6cef785befd8ff725c7eca57478838524a400f3785b27fd4986741f573f431ddebadb32c456d99650f6456f50f87f034809b79f140d85c2989e9a53b1a04dcecfda61bb8abcefc179d30330e05b549bfecf8eddf6b8403efa54620bba7ff0c051153be0e446b087a49b3c818b2be818d18a09ad0470203a28d01c873d425e5eade59190d9f9d724aeb9bf1a3faad7b5666cbc0d86d0533ad1862a5f4e410618895d6e51fc407dc5aaf56d816c59a7a4cc9d48830b0a52c07e4b33041fce5448f02217abcd434c3fc3bfd6e90e999b15143c364174b865e2aaa9cbb42056bbe493703cbeadcaabe67685e576bb273662cfe73839f0f892b91a1495ae976bd44822864ca26f6a48ddddaf5462f39d199af136ef654bb0dcab9b7786bfd327d1d59792f4a4b01d041546cbee93127bdd5453bf34228df62084ae7f41dc89df9dfc95cc0e97c56de263b36902ece419ac6e97ff0712d2c4f2619c82ba2c6abca1fa7fde87f872525058abf502e63f472c4a24543cc04a6b57e602d99db1240cb9be9d866179dc2ca249b8b3cea62098c48feba860036545ae472908efbe8af5a9560063c7955fda5c846592b88d2e991b80a488febd77bb5b0cacf406792b4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private theorem fact : Nat.factorial 775=smallP := by decide +kernel
private theorem coversSmall : ∀ t : Fin 776, t.val.Prime → t.val∣smallP := by
  intro t tpr;rw [←fact,tpr.dvd_factorial];omega
private theorem large_coprime {p : ℕ} (small : 775 < p) (pr : p.Prime) : p.Coprime smallP := by
  apply pr.coprime_iff_not_dvd.mpr
  rw [←fact,pr.dvd_factorial];omega
def quick (z : ℕ) := if z ≤ 775 then decide z.Prime else decide (z.Coprime smallP)
theorem quick_iff {z : ℕ} (cap : z ≤ 600000) : quick z=true ↔ z.Prime := by
  unfold quick
  split
  next => simp
  next far =>
    rw [decide_eq_true_eq]
    refine ⟨fun cop => ?_,large_coprime (by omega)⟩
    by_contra bad
    have sq := Nat.minFac_sq_le_self (show 0 < z by omega) bad
    have hi : z.minFac ≤ 775 := by
      by_contra! big
      have e := Nat.mul_le_mul big big
      rw [pow_two] at sq;omega
    have prime := Nat.minFac_prime (show z≠1 by omega)
    have two := prime.two_le
    have d := Nat.dvd_gcd (Nat.minFac_dvd z) (coversSmall ⟨z.minFac,by omega⟩ prime)
    have eq : Nat.gcd z smallP=1 := cop
    rw [eq] at d
    have one := Nat.le_of_dvd (by decide : 0 < 1) d;omega
def fastProduct : ℕ → ℕ → ℕ
  | 0,s => let v:=8*s+1; if v ≤ 600000 && quick v then v else 1
  | d+1,s => if 75000 < s then 1 else fastProduct d s * fastProduct d (s+2^d)
theorem fast_exact (d s : ℕ) : fastProduct d s=product d s := by
  induction d generalizing s with
  | zero =>
    simp only [fastProduct,product,Bool.and_eq_true,decide_eq_true_eq]
    by_cases h : 8*s+1 ≤ 600000
    · simp [h,quick_iff h]
    · simp [h]
  | succ d ih => simp only [fastProduct,product,ih]
end PowerfulEuclid.Cube.Sieve
