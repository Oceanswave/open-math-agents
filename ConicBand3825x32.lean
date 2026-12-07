import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve61297a0 : Chart := ⟨61297,15164567,590328,1944,121,7537189,-241,-15,0,1,1,-934395,340289,20,9⟩
private def box61297a0 := curve61297a0.asBox
private theorem pass61297a0 : window curve61297a0 box61297a0 qs29 0 10=true := by decide +kernel
private theorem no61297a0 {u v:ℤ} : ¬ Parameters curve61297a0 u v := by
  apply misses (b:=box61297a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61297a0
private def shape61297o0 : Shape 61297:=primeShape curve61297a0 (by
  constructor
  · change Nat.Prime 61297;norm_num
  · decide +kernel) no61297a0
theorem viaConic61297 : PowerfulEuclid.Cube.Primitive.SquareGoal 61297:=squareGoal (by decide +kernel) (clearNorm 61297 61297 (by norm_num) (by decide) (by decide) [shape61297o0] (by decide +kernel))
private def curve61409a0 : Chart := ⟨61409,14772823,3652540,4188853353872,2575296504243,9079194877567145,-1951927502955,-1200040118437,-13684,57893383267751423493,-19553,82723569353576701517,339824,29,17⟩
private def box61409a0 := curve61409a0.asBox
private theorem pass61409a0 : window curve61409a0 box61409a0 qs29 0 18=true := by decide +kernel
private theorem no61409a0 {u v:ℤ} : ¬ Parameters curve61409a0 u v := by
  apply misses (b:=box61409a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61409a0
private def shape61409o0 : Shape 61409:=primeShape curve61409a0 (by
  constructor
  · change Nat.Prime 61409;norm_num
  · decide +kernel) no61409a0
theorem viaConic61409 : PowerfulEuclid.Cube.Primitive.SquareGoal 61409:=squareGoal (by decide +kernel) (clearNorm 61409 61409 (by norm_num) (by decide) (by decide) [shape61409o0] (by decide +kernel))
private def curve61441a0 : Chart := ⟨61441,4089825,14670136,2896425,4913,5821774920,-1403702,-2381,5,-14107109797,-37,104392612498,339691,62,6⟩
private def box61441a0 := curve61441a0.asBox
private theorem pass61441a0 : window curve61441a0 box61441a0 qs29 0 7=true := by decide +kernel
private theorem no61441a0 {u v:ℤ} : ¬ Parameters curve61441a0 u v := by
  apply misses (b:=box61441a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61441a0
private def shape61441o0 : Shape 61441:=primeShape curve61441a0 (by
  constructor
  · change Nat.Prime 61441;norm_num
  · decide +kernel) no61441a0
theorem viaConic61441 : PowerfulEuclid.Cube.Primitive.SquareGoal 61441:=squareGoal (by decide +kernel) (clearNorm 61441 61441 (by norm_num) (by decide) (by decide) [shape61441o0] (by decide +kernel))
private def curve61489a0 : Chart := ⟨61489,15224040,843913,1330765979416373221537969810875625440367,475999089618323238007979245998842089630,4737330601296147263663635433507691142114490,654083561918398744516632347427003576944,233957874504736017714294641508565162863,381618159950346919,888575371636925520104194284354429552588194562116824235289337,323060686278070589,752227748826647043633035522002536177703267926827872505501068,339492,16,16⟩
private def box61489a0 := curve61489a0.asBox
private theorem pass61489a0 : window curve61489a0 box61489a0 qs29 0 17=true := by decide +kernel
private theorem no61489a0 {u v:ℤ} : ¬ Parameters curve61489a0 u v := by
  apply misses (b:=box61489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤16 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61489a0
private def curve61489a1 : Chart := ⟨61489,15224040,843913,136534418420503939518848047080088760898235595778318721991,48836730003101681648279505517603970696113747920236691540,486042391059838479384072744856048017948868201923192105104460,-54623841411104991206323993967961063849435511283374693528,-19538295366011294315315946588796065161505163572370727209,79583020360176032812371058,-15475142616228128033804412088320841126038352675761996548867165568092092796982621674613,-236526484608546554564388441,45993241589307391129641298446632255299095524424776153727283814989502072045007420136454,339492,24,11⟩
private def box61489a1 := curve61489a1.asBox
private theorem pass61489a1 : window curve61489a1 box61489a1 qs29 0 12=true := by decide +kernel
private theorem no61489a1 {u v:ℤ} : ¬ Parameters curve61489a1 u v := by
  apply misses (b:=box61489a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61489a1
private def shape61489o0 : Shape 61489:=doubleShape curve61489a0 curve61489a1 17 3617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no61489a0 no61489a1
private def curve61489a2 : Chart := ⟨61489,15061545,2373488,1598427643767553222614012019788181877530897,756202166275375828250553811007388327669540,4912347353275957483180275896987730614198861355,261543075317004175333706070705169531271914,123733746034865151222766250999117424410713,-10206677822154447757,-8203963487446586789414079601663457494037431555675557976187505520,15162243536315413949,12187167512009118800974619670049038612416551414742795490067432747,339492,19,17⟩
private def box61489a2 := curve61489a2.asBox
private theorem pass61489a2 : window curve61489a2 box61489a2 qs29 0 18=true := by decide +kernel
private theorem no61489a2 {u v:ℤ} : ¬ Parameters curve61489a2 u v := by
  apply misses (b:=box61489a2) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61489a2
private def curve61489a3 : Chart := ⟨61489,15061545,2373488,75722069084881362162778729238297865381523729016509214070673,35823449929683786873507210186761619591422023507693550431335,232711882297379937912063749977123340814262991593303294867070340,18561994870435806243153705087127339340544947051714386046510,8781517751327122443122978657187124558345397053601358975187,2895105777581815635764923496,165152507105760348669424941605717208928896704936952612670192197015179649548840527455611329,3374323341851223175469557111,192489671364509746919599119424667771155570778962704454502765924562700994508366894287942995,339492,19,17⟩
private def box61489a3 := curve61489a3.asBox
private theorem pass61489a3 : window curve61489a3 box61489a3 qs29 0 18=true := by decide +kernel
private theorem no61489a3 {u v:ℤ} : ¬ Parameters curve61489a3 u v := by
  apply misses (b:=box61489a3) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤17 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61489a3
private def shape61489o1 : Shape 61489:=doubleShape curve61489a2 curve61489a3 17 3617 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no61489a2 no61489a3
theorem viaConic61489 : PowerfulEuclid.Cube.Primitive.SquareGoal 61489:=squareGoal (by decide +kernel) (clearNorm 61489 17 (by norm_num) (by decide) (by decide) [shape61489o0,shape61489o1] (by decide +kernel))
private def curve61553a0 : Chart := ⟨61553,15216536,1291241,1335405546513586998710,1190131511823277952323,1215940156567527975819514,-73956120677155228897,-65910696522026172963,229145701,-15430672784233699181537468465296,-213047028,14346588054564789186564709442989,339227,42,34⟩
private def box61553a0 := curve61553a0.asBox
private theorem pass61553a0 : window curve61553a0 box61553a0 qs29 0 35=true := by decide +kernel
private theorem no61553a0 {u v:ℤ} : ¬ Parameters curve61553a0 u v := by
  apply misses (b:=box61553a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤34 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61553a0
private def shape61553o0 : Shape 61553:=primeShape curve61553a0 (by
  constructor
  · change Nat.Prime 61553;norm_num
  · decide +kernel) no61553a0
theorem viaConic61553 : PowerfulEuclid.Cube.Primitive.SquareGoal 61553:=squareGoal (by decide +kernel) (clearNorm 61553 61553 (by norm_num) (by decide) (by decide) [shape61553o0] (by decide +kernel))
private def curve61681a0 : Chart := ⟨61681,10238580,11394721,15185254299889,648555496938,46175601203699604,-6677313300049,-285185098649,-5539,112466610954441397666,103667,-2104906329267751646839,338699,34,9⟩
private def box61681a0 := curve61681a0.asBox
private theorem pass61681a0 : window curve61681a0 box61681a0 qs29 0 10=true := by decide +kernel
private theorem no61681a0 {u v:ℤ} : ¬ Parameters curve61681a0 u v := by
  apply misses (b:=box61681a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass61681a0
private def shape61681o0 : Shape 61681:=primeShape curve61681a0 (by
  constructor
  · change Nat.Prime 61681;norm_num
  · decide +kernel) no61681a0
theorem viaConic61681 : PowerfulEuclid.Cube.Primitive.SquareGoal 61681:=squareGoal (by decide +kernel) (clearNorm 61681 61681 (by norm_num) (by decide) (by decide) [shape61681o0] (by decide +kernel))
private def ws : Array ℕ:=#[7,13,3,23,5,3,0,7,3,5,43,3,29,0,3,0,11,3,0,5,3,7,0,3,5,229,3,11,7,3,0,103]
private def accepted : List ℕ:=[61297,61409,61441,61489,61553,61681]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(3825+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange3825 {b : ℕ} (lo : 61201≤b) (hi : b<61713) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-3825,by omega⟩
  have eq : 16*(3825+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic61297
  · exact viaConic61409
  · exact viaConic61441
  · exact viaConic61489
  · exact viaConic61553
  · exact viaConic61681
#print axioms conicRange3825
end PrimeQuartic191889.AllSmall
