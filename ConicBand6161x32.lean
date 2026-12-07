import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve98641a0 : Chart := ⟨98641,26441415,16144136,22230069325864,614336355,114307791802399425,-1794355847523,-49587701,-20023,184745019739545824154,88297,-814684663034644041119,238169,22,5⟩
private def box98641a0 := curve98641a0.asBox
private theorem pass98641a0 : window curve98641a0 box98641a0 qs29 0 6=true := by decide +kernel
private theorem no98641a0 {u v:ℤ} : ¬ Parameters curve98641a0 u v := by
  apply misses (b:=box98641a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤5 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98641a0
private def shape98641o0 : Shape 98641:=primeShape curve98641a0 (by
  constructor
  · change Nat.Prime 98641;norm_num
  · decide +kernel) no98641a0
theorem viaConic98641 : PowerfulEuclid.Cube.Primitive.SquareGoal 98641:=squareGoal (by decide +kernel) (clearNorm 98641 98641 (by norm_num) (by decide) (by decide) [shape98641o0] (by decide +kernel))
private def curve98689a0 : Chart := ⟨98689,26936388,15349735,16430829217,8957952,85249949188590,100194112,54625,1100,571833419275901,599,311389289223877,238082,16,7⟩
private def box98689a0 := curve98689a0.asBox
private theorem pass98689a0 : window curve98689a0 box98689a0 qs29 0 8=true := by decide +kernel
private theorem no98689a0 {u v:ℤ} : ¬ Parameters curve98689a0 u v := by
  apply misses (b:=box98689a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤7 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98689a0
private def shape98689o0 : Shape 98689:=primeShape curve98689a0 (by
  constructor
  · change Nat.Prime 98689;norm_num
  · decide +kernel) no98689a0
theorem viaConic98689 : PowerfulEuclid.Cube.Primitive.SquareGoal 98689:=squareGoal (by decide +kernel) (clearNorm 98689 98689 (by norm_num) (by decide) (by decide) [shape98689o0] (by decide +kernel))
private def curve98737a0 : Chart := ⟨98737,26468388,16186753,77717830145537048107,40957592946704327502,111445349540098577097624,38311594410365753596,20190356396473607899,-5175865,-284350797466605755024846732979,-91622976,-5033567585681558520962855796937,237995,260,1⟩
private def box98737a0 := curve98737a0.asBox
private theorem pass98737a0 : window curve98737a0 box98737a0 qs29 0 2=true := by decide +kernel
private theorem no98737a0 {u v:ℤ} : ¬ Parameters curve98737a0 u v := by
  apply misses (b:=box98737a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤1 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98737a0
private def shape98737o0 : Shape 98737:=primeShape curve98737a0 (by
  constructor
  · change Nat.Prime 98737;norm_num
  · decide +kernel) no98737a0
theorem viaConic98737 : PowerfulEuclid.Cube.Primitive.SquareGoal 98737:=squareGoal (by decide +kernel) (clearNorm 98737 98737 (by norm_num) (by decide) (by decide) [shape98737o0] (by decide +kernel))
private def curve98801a0 : Chart := ⟨98801,20770724,23087585,26669180331420168349,4927248221557835264,90560096853951570222130,-9859721164349255773,-1821626797988245579,-13564379,454142095240578026877676072871,-106393592,3562109904998319527623675363627,237879,32,6⟩
private def box98801a0 := curve98801a0.asBox
private theorem pass98801a0 : window curve98801a0 box98801a0 qs29 0 7=true := by decide +kernel
private theorem no98801a0 {u v:ℤ} : ¬ Parameters curve98801a0 u v := by
  apply misses (b:=box98801a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98801a0
private def shape98801o0 : Shape 98801:=primeShape curve98801a0 (by
  constructor
  · change Nat.Prime 98801;norm_num
  · decide +kernel) no98801a0
theorem viaConic98801 : PowerfulEuclid.Cube.Primitive.SquareGoal 98801:=squareGoal (by decide +kernel) (clearNorm 98801 98801 (by norm_num) (by decide) (by decide) [shape98801o0] (by decide +kernel))
private def curve98849a0 : Chart := ⟨98849,30709393,4774840,19884532114801969,9801816321024,110183775893946170585,-1798299447479196,-886447856687,-911537,9083193942512846542692401,-1985959,19789488258709048790206934,237793,10,9⟩
private def box98849a0 := curve98849a0.asBox
private theorem pass98849a0 : window curve98849a0 box98849a0 qs29 0 10=true := by decide +kernel
private theorem no98849a0 {u v:ℤ} : ¬ Parameters curve98849a0 u v := by
  apply misses (b:=box98849a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98849a0
private def shape98849o0 : Shape 98849:=primeShape curve98849a0 (by
  constructor
  · change Nat.Prime 98849;norm_num
  · decide +kernel) no98849a0
theorem viaConic98849 : PowerfulEuclid.Cube.Primitive.SquareGoal 98849:=squareGoal (by decide +kernel) (clearNorm 98849 98849 (by norm_num) (by decide) (by decide) [shape98849o0] (by decide +kernel))
private def curve98897a0 : Chart := ⟨98897,29163188,10806577,10382516274226689,61468672268746,55944527043656130908,-2006051529761218,-11876631905043,933085,-10085984087703556850959658,1098418,-11873116028708172898629177,237706,14,8⟩
private def box98897a0 := curve98897a0.asBox
private theorem pass98897a0 : window curve98897a0 box98897a0 qs29 0 9=true := by decide +kernel
private theorem no98897a0 {u v:ℤ} : ¬ Parameters curve98897a0 u v := by
  apply misses (b:=box98897a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98897a0
private def shape98897o0 : Shape 98897:=primeShape curve98897a0 (by
  constructor
  · change Nat.Prime 98897;norm_num
  · decide +kernel) no98897a0
theorem viaConic98897 : PowerfulEuclid.Cube.Primitive.SquareGoal 98897:=squareGoal (by decide +kernel) (clearNorm 98897 98897 (by norm_num) (by decide) (by decide) [shape98897o0] (by decide +kernel))
private def curve98929a0 : Chart := ⟨98929,30350367,6860620,81723198910752,1226621470603,448641613517611995,-40425640693027,-606767227640,36077,-8006478171052770712140,214607,-47627193526488398819753,237648,24,4⟩
private def box98929a0 := curve98929a0.asBox
private theorem pass98929a0 : window curve98929a0 box98929a0 qs29 0 5=true := by decide +kernel
private theorem no98929a0 {u v:ℤ} : ¬ Parameters curve98929a0 u v := by
  apply misses (b:=box98929a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98929a0
private def shape98929o0 : Shape 98929:=primeShape curve98929a0 (by
  constructor
  · change Nat.Prime 98929;norm_num
  · decide +kernel) no98929a0
theorem viaConic98929 : PowerfulEuclid.Cube.Primitive.SquareGoal 98929:=squareGoal (by decide +kernel) (clearNorm 98929 98929 (by norm_num) (by decide) (by decide) [shape98929o0] (by decide +kernel))
private def curve98993a0 : Chart := ⟨98993,29702761,9372256,667853901920998409825,14970273198497259489,3613063023508127102152712,-36984643922271724309,-829028956891598068,127436155,-25498120589852659686461504193848,416773438,-83390301447587467551658029524835,237533,13,8⟩
private def box98993a0 := curve98993a0.asBox
private theorem pass98993a0 : window curve98993a0 box98993a0 qs29 0 9=true := by decide +kernel
private theorem no98993a0 {u v:ℤ} : ¬ Parameters curve98993a0 u v := by
  apply misses (b:=box98993a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass98993a0
private def shape98993o0 : Shape 98993:=primeShape curve98993a0 (by
  constructor
  · change Nat.Prime 98993;norm_num
  · decide +kernel) no98993a0
theorem viaConic98993 : PowerfulEuclid.Cube.Primitive.SquareGoal 98993:=squareGoal (by decide +kernel) (clearNorm 98993 98993 (by norm_num) (by decide) (by decide) [shape98993o0] (by decide +kernel))
private def curve99041a0 : Chart := ⟨99041,31155680,910289,311118115,172701776,1410188195440,-58270496,-32345973,-141,37240851596926,179,-47277393162055,237447,15,10⟩
private def box99041a0 := curve99041a0.asBox
private theorem pass99041a0 : window curve99041a0 box99041a0 qs29 0 11=true := by decide +kernel
private theorem no99041a0 {u v:ℤ} : ¬ Parameters curve99041a0 u v := by
  apply misses (b:=box99041a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤10 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass99041a0
private def shape99041o0 : Shape 99041:=primeShape curve99041a0 (by
  constructor
  · change Nat.Prime 99041;norm_num
  · decide +kernel) no99041a0
theorem viaConic99041 : PowerfulEuclid.Cube.Primitive.SquareGoal 99041:=squareGoal (by decide +kernel) (clearNorm 99041 99041 (by norm_num) (by decide) (by decide) [shape99041o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,11,7,3,0,13,3,0,5,3,0,37,3,5,0,3,7,0,3,61,0,3,0,5,3,29,0,3,5,0,3,13]
private def accepted : List ℕ:=[98641,98689,98737,98801,98849,98897,98929,98993,99041]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(6161+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange6161 {b : ℕ} (lo : 98577≤b) (hi : b<99089) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-6161,by omega⟩
  have eq : 16*(6161+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic98641
  · exact viaConic98689
  · exact viaConic98737
  · exact viaConic98801
  · exact viaConic98849
  · exact viaConic98897
  · exact viaConic98929
  · exact viaConic98993
  · exact viaConic99041
#print axioms conicRange6161
end PrimeQuartic191889.AllSmall
