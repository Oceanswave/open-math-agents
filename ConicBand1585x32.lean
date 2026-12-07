import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve25409a0 : Chart := ⟨25409,3812065,1368448,4106677991,1221982416,6697974658057,-1402347747,-417282361,-218,498614683889705,-1221,2792699674446467,658700,35,34⟩
private def box25409a0 := curve25409a0.asBox
private theorem pass25409a0 : window curve25409a0 box25409a0 qs29 0 35=true := by decide +kernel
private theorem no25409a0 {u v:ℤ} : ¬ Parameters curve25409a0 u v := by
  apply misses (b:=box25409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤34 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25409a0
private def shape25409o0 : Shape 25409:=primeShape curve25409a0 (by
  constructor
  · change Nat.Prime 25409;norm_num
  · decide +kernel) no25409a0
theorem viaConic25409 : PowerfulEuclid.Cube.Primitive.SquareGoal 25409:=squareGoal (by decide +kernel) (clearNorm 25409 25409 (by norm_num) (by decide) (by decide) [shape25409o0] (by decide +kernel))
private def curve25457a0 : Chart := ⟨25457,2154647,3443128,23553608,2154647,28911249323,7342529,671683,11,99139739117,122,1099549833843,657768,58,25⟩
private def box25457a0 := curve25457a0.asBox
private theorem pass25457a0 : window curve25457a0 box25457a0 qs29 0 26=true := by decide +kernel
private theorem no25457a0 {u v:ℤ} : ¬ Parameters curve25457a0 u v := by
  apply misses (b:=box25457a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤25 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25457a0
private def shape25457o0 : Shape 25457:=primeShape curve25457a0 (by
  constructor
  · change Nat.Prime 25457;norm_num
  · decide +kernel) no25457a0
theorem viaConic25457 : PowerfulEuclid.Cube.Primitive.SquareGoal 25457:=squareGoal (by decide +kernel) (clearNorm 25457 25457 (by norm_num) (by decide) (by decide) [shape25457o0] (by decide +kernel))
private def curve25537a0 : Chart := ⟨25537,3897567,1209392,95827365904,4625301609,186106004269689,-39435678057,-1903442753,73,-5590916510875181,9034,-691895065195155961,656222,39,22⟩
private def box25537a0 := curve25537a0.asBox
private theorem pass25537a0 : window curve25537a0 box25537a0 qs29 0 23=true := by decide +kernel
private theorem no25537a0 {u v:ℤ} : ¬ Parameters curve25537a0 u v := by
  apply misses (b:=box25537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤22 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25537a0
private def shape25537o0 : Shape 25537:=primeShape curve25537a0 (by
  constructor
  · change Nat.Prime 25537;norm_num
  · decide +kernel) no25537a0
theorem viaConic25537 : PowerfulEuclid.Cube.Primitive.SquareGoal 25537:=squareGoal (by decide +kernel) (clearNorm 25537 25537 (by norm_num) (by decide) (by decide) [shape25537o0] (by decide +kernel))
private def curve25601a0 : Chart := ⟨25601,4095520,76799,8770871,301840,17727975760,-897573,-30889,-20,36284087149,89,-161464187813,654991,73,9⟩
private def box25601a0 := curve25601a0.asBox
private theorem pass25601a0 : window curve25601a0 box25601a0 qs29 0 10=true := by decide +kernel
private theorem no25601a0 {u v:ℤ} : ¬ Parameters curve25601a0 u v := by
  apply misses (b:=box25601a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25601a0
private def shape25601o0 : Shape 25601:=primeShape curve25601a0 (by
  constructor
  · change Nat.Prime 25601;norm_num
  · decide +kernel) no25601a0
theorem viaConic25601 : PowerfulEuclid.Cube.Primitive.SquareGoal 25601:=squareGoal (by decide +kernel) (clearNorm 25601 25601 (by norm_num) (by decide) (by decide) [shape25601o0] (by decide +kernel))
private def curve25633a0 : Chart := ⟨25633,4043736,700271,67291961580,34717367,135305584742724,2963511157,1528939,-817,-4868342869927054,5824,34704074509737041,654378,29,28⟩
private def box25633a0 := curve25633a0.asBox
private theorem pass25633a0 : window curve25633a0 box25633a0 qs29 0 29=true := by decide +kernel
private theorem no25633a0 {u v:ℤ} : ¬ Parameters curve25633a0 u v := by
  apply misses (b:=box25633a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤28 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25633a0
private def shape25633o0 : Shape 25633:=primeShape curve25633a0 (by
  constructor
  · change Nat.Prime 25633;norm_num
  · decide +kernel) no25633a0
theorem viaConic25633 : PowerfulEuclid.Cube.Primitive.SquareGoal 25633:=squareGoal (by decide +kernel) (clearNorm 25633 25633 (by norm_num) (by decide) (by decide) [shape25633o0] (by decide +kernel))
private def curve25793a0 : Chart := ⟨25793,3855071,1515904,502248169437806603,5443163073879875,981861220257216581308,148936988785821235,1614119009336142,-11415873,-3323865505972153080742213226,6811115,1983136130343209094086759693,651331,37,23⟩
private def box25793a0 := curve25793a0.asBox
private theorem pass25793a0 : window curve25793a0 box25793a0 qs29 0 24=true := by decide +kernel
private theorem no25793a0 {u v:ℤ} : ¬ Parameters curve25793a0 u v := by
  apply misses (b:=box25793a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤23 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25793a0
private def shape25793o0 : Shape 25793:=primeShape curve25793a0 (by
  constructor
  · change Nat.Prime 25793;norm_num
  · decide +kernel) no25793a0
theorem viaConic25793 : PowerfulEuclid.Cube.Primitive.SquareGoal 25793:=squareGoal (by decide +kernel) (clearNorm 25793 25793 (by norm_num) (by decide) (by decide) [shape25793o0] (by decide +kernel))
private def curve25841a0 : Chart := ⟨25841,4152161,122780,563766041702185,942248213504,1148719342182111193,5606343635951,9370140953,-111913,-1278425053099108582647,-1060011,-12108911555946486894286,650423,59,11⟩
private def box25841a0 := curve25841a0.asBox
private theorem pass25841a0 : window curve25841a0 box25841a0 qs29 0 12=true := by decide +kernel
private theorem no25841a0 {u v:ℤ} : ¬ Parameters curve25841a0 u v := by
  apply misses (b:=box25841a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass25841a0
private def shape25841o0 : Shape 25841:=primeShape curve25841a0 (by
  constructor
  · change Nat.Prime 25841;norm_num
  · decide +kernel) no25841a0
theorem viaConic25841 : PowerfulEuclid.Cube.Primitive.SquareGoal 25841:=squareGoal (by decide +kernel) (clearNorm 25841 25841 (by norm_num) (by decide) (by decide) [shape25841o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,3,67,0,3,13,0,3,71,5,3,0,11,3,5,0,3,0,13,3,61,7,3,11,5,3,149,0,3,5,0,3]
private def accepted : List ℕ:=[25409,25457,25537,25601,25633,25793,25841]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(1585+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange1585 {b : ℕ} (lo : 25361≤b) (hi : b<25873) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-1585,by omega⟩
  have eq : 16*(1585+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic25409
  · exact viaConic25457
  · exact viaConic25537
  · exact viaConic25601
  · exact viaConic25633
  · exact viaConic25793
  · exact viaConic25841
#print axioms conicRange1585
end PrimeQuartic191889.AllSmall
