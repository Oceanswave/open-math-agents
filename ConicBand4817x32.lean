import WiderConicSearch
namespace PrimeQuartic191889.AllSmall
open PowerfulEuclid.Cube.Primitive
set_option maxRecDepth 100000
set_option maxHeartbeats 0
private def curve77137a0 : Chart := ⟨77137,20228868,7054577,5904379113399,114601798976,26370436268733198,-1727978806262,-33539424889,-22346,172457182054482293005,-15969,123242134620425478251,286405,18,8⟩
private def box77137a0 := curve77137a0.asBox
private theorem pass77137a0 : window curve77137a0 box77137a0 qs29 0 9=true := by decide +kernel
private theorem no77137a0 {u v:ℤ} : ¬ Parameters curve77137a0 u v := by
  apply misses (b:=box77137a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77137a0
private def shape77137o0 : Shape 77137:=primeShape curve77137a0 (by
  constructor
  · change Nat.Prime 77137;norm_num
  · decide +kernel) no77137a0
theorem viaConic77137 : PowerfulEuclid.Cube.Primitive.SquareGoal 77137:=squareGoal (by decide +kernel) (clearNorm 77137 77137 (by norm_num) (by decide) (by decide) [shape77137o0] (by decide +kernel))
private def curve77153a0 : Chart := ⟨77153,15340439,14964316,2389408268773979,31485645497033,9236662631115393748,-153190932262674,-2018623376179,32648,-19333672601725393836321,1981319,-1173308406811380653956925,286360,43,4⟩
private def box77153a0 := curve77153a0.asBox
private theorem pass77153a0 : window curve77153a0 box77153a0 qs29 0 5=true := by decide +kernel
private theorem no77153a0 {u v:ℤ} : ¬ Parameters curve77153a0 u v := by
  apply misses (b:=box77153a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤4 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77153a0
private def shape77153o0 : Shape 77153:=primeShape curve77153a0 (by
  constructor
  · change Nat.Prime 77153;norm_num
  · decide +kernel) no77153a0
theorem viaConic77153 : PowerfulEuclid.Cube.Primitive.SquareGoal 77153:=squareGoal (by decide +kernel) (clearNorm 77153 77153 (by norm_num) (by decide) (by decide) [shape77153o0] (by decide +kernel))
private def curve77201a0 : Chart := ⟨77201,18955024,10041145,30763951954829123,6557538171134808,114337309798504117600,-5707238912739366,-1216535413818949,619089,-13131821955101089911126115,-3040202,64487321486155050000864879,286227,19,11⟩
private def box77201a0 := curve77201a0.asBox
private theorem pass77201a0 : window curve77201a0 box77201a0 qs29 0 12=true := by decide +kernel
private theorem no77201a0 {u v:ℤ} : ¬ Parameters curve77201a0 u v := by
  apply misses (b:=box77201a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77201a0
private def shape77201o0 : Shape 77201:=primeShape curve77201a0 (by
  constructor
  · change Nat.Prime 77201;norm_num
  · decide +kernel) no77201a0
theorem viaConic77201 : PowerfulEuclid.Cube.Primitive.SquareGoal 77201:=squareGoal (by decide +kernel) (clearNorm 77201 77201 (by norm_num) (by decide) (by decide) [shape77201o0] (by decide +kernel))
private def curve77249a0 : Chart := ⟨77249,15970943,14349400,923284543358151,71525054951,3689526325919911420,-190915646315354,-14789863203,-307547,234632444586148773800940,146114,-111472669244897664211163,286093,18,11⟩
private def box77249a0 := curve77249a0.asBox
private theorem pass77249a0 : window curve77249a0 box77249a0 qs29 0 12=true := by decide +kernel
private theorem no77249a0 {u v:ℤ} : ¬ Parameters curve77249a0 u v := by
  apply misses (b:=box77249a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77249a0
private def shape77249o0 : Shape 77249:=primeShape curve77249a0 (by
  constructor
  · change Nat.Prime 77249;norm_num
  · decide +kernel) no77249a0
theorem viaConic77249 : PowerfulEuclid.Cube.Primitive.SquareGoal 77249:=squareGoal (by decide +kernel) (clearNorm 77249 77249 (by norm_num) (by decide) (by decide) [shape77249o0] (by decide +kernel))
private def curve77377a0 : Chart := ⟨77377,21157748,3952377,1778128034280444,2896323879811,8176453769277956578,13742371969085,22384417394,-37214,-2351635508540798398057,865385,54685604733664180730439,285738,17,8⟩
private def box77377a0 := curve77377a0.asBox
private theorem pass77377a0 : window curve77377a0 box77377a0 qs29 0 9=true := by decide +kernel
private theorem no77377a0 {u v:ℤ} : ¬ Parameters curve77377a0 u v := by
  apply misses (b:=box77377a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤8 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77377a0
private def shape77377o0 : Shape 77377:=primeShape curve77377a0 (by
  constructor
  · change Nat.Prime 77377;norm_num
  · decide +kernel) no77377a0
theorem viaConic77377 : PowerfulEuclid.Cube.Primitive.SquareGoal 77377:=squareGoal (by decide +kernel) (clearNorm 77377 77377 (by norm_num) (by decide) (by decide) [shape77377o0] (by decide +kernel))
private def curve77393a0 : Chart := ⟨77393,21330304,2928679,3255194645839582326759001617944040467374951,2350205079945174576055426495540721914630030,7962033901848773456114787989291585305310018758,273208249027641379201945751080991229846491,197252540817595048778338970612665103288781,-2311128838045181860,-1544418604297879568115137650167004468792377522584539864637717219,-40726277520673483761,-27215454046226134301831044531838777969112260060147551701511772581,285694,43,9⟩
private def box77393a0 := curve77393a0.asBox
private theorem pass77393a0 : window curve77393a0 box77393a0 qs29 0 10=true := by decide +kernel
private theorem no77393a0 {u v:ℤ} : ¬ Parameters curve77393a0 u v := by
  apply misses (b:=box77393a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77393a0
private def curve77393a1 : Chart := ⟨77393,21330304,2928679,171481657569352351955716868809235424728272575460067395755028970063,123807362257738132591450592925786593811766846332136362132495011520,419435062925478553136404292248061932147355576084272539218473795729664,-2636900958578380572811797733929682155944613756360802562484460833,-1903805671370170286978486454385400801135756068970980573232898193,3974123777328579380375665521411,-25631986606372914420937496428614703516473705963480731527347570597772255791908722923653953750971238,-775774830266602067448738294800,5003530632938992183917317248248130845524890504731272026282717685445094945951453774051529807174091,285694,21,19⟩
private def box77393a1 := curve77393a1.asBox
private theorem pass77393a1 : window curve77393a1 box77393a1 qs29 0 20=true := by decide +kernel
private theorem no77393a1 {u v:ℤ} : ¬ Parameters curve77393a1 u v := by
  apply misses (b:=box77393a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤19 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77393a1
private def shape77393o0 : Shape 77393:=doubleShape curve77393a0 curve77393a1 193 401 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no77393a0 no77393a1
private def shape77393o1 : Shape 77393:=badShape 77393 193 3500359 21243976 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
theorem viaConic77393 : PowerfulEuclid.Cube.Primitive.SquareGoal 77393:=squareGoal (by decide +kernel) (clearNorm 77393 193 (by norm_num) (by decide) (by decide) [shape77393o0,shape77393o1] (by decide +kernel))
private def curve77489a0 : Chart := ⟨77489,17679895,12357488,14733271403442097168,1039390349338618263,58653101141089191728629,-2432664624737616359,-171617563057923812,-18748578,181569276860212208179416076531,50989777,-493806886962492871072462227937,285429,18,11⟩
private def box77489a0 := curve77489a0.asBox
private theorem pass77489a0 : window curve77489a0 box77489a0 qs29 0 12=true := by decide +kernel
private theorem no77489a0 {u v:ℤ} : ¬ Parameters curve77489a0 u v := by
  apply misses (b:=box77489a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤11 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77489a0
private def shape77489o0 : Shape 77489:=primeShape curve77489a0 (by
  constructor
  · change Nat.Prime 77489;norm_num
  · decide +kernel) no77489a0
theorem viaConic77489 : PowerfulEuclid.Cube.Primitive.SquareGoal 77489:=squareGoal (by decide +kernel) (clearNorm 77489 77489 (by norm_num) (by decide) (by decide) [shape77489o0] (by decide +kernel))
private def curve77521a0 : Chart := ⟨77521,20496556,6764175,813443219240,1625724661,3680274305347218,-291463434741,-582510595,-345,454942091515090682,12847,-16940988549838753599,285340,13,12⟩
private def box77521a0 := curve77521a0.asBox
private theorem pass77521a0 : window curve77521a0 box77521a0 qs29 0 13=true := by decide +kernel
private theorem no77521a0 {u v:ℤ} : ¬ Parameters curve77521a0 u v := by
  apply misses (b:=box77521a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77521a0
private def shape77521o0 : Shape 77521:=primeShape curve77521a0 (by
  constructor
  · change Nat.Prime 77521;norm_num
  · decide +kernel) no77521a0
theorem viaConic77521 : PowerfulEuclid.Cube.Primitive.SquareGoal 77521:=squareGoal (by decide +kernel) (clearNorm 77521 77521 (by norm_num) (by decide) (by decide) [shape77521o0] (by decide +kernel))
private def shape77537o0 : Shape 77537:=badShape 77537 17 12098383 17882408 (by norm_num) (by decide) (by decide +kernel) (by decide +kernel)
private def curve77537a0 : Chart := ⟨77537,13838528,16572463,155996301525173976975898332094402208123263,9658746898561701651781720554201371787328,534347283221421957982006145910147265641032696,62338262444831667398924296768929198214461,3859767784004658362231393856695018817343,1999748173713162163,427011238731883727776097237273769695017377628544368195592985700,-5610911203263458278,-1198111929699302929086759784904729443972608942548956875621680973,285296,33,6⟩
private def box77537a0 := curve77537a0.asBox
private theorem pass77537a0 : window curve77537a0 box77537a0 qs29 0 7=true := by decide +kernel
private theorem no77537a0 {u v:ℤ} : ¬ Parameters curve77537a0 u v := by
  apply misses (b:=box77537a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤6 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77537a0
private def curve77537a1 : Chart := ⟨77537,13838528,16572463,255962375936599404591194260731525782980805805512609042175127,15848297555146962235974726495730121948476153174315201801792,876769505781338415996848431992875753031520900725420647277766456,94706902214530941616073405414934454400237851079994845043533,5863921059999338466180453355452677314727871308966315078631,-4065760220608793775927162152,-1318963257714395827003094682940462177505509031445884642918199505826182101832388302996834071,524434595038274065305847425,170130535102298156727106592158733865319814886104600199461618258200260316475851565294715863,285296,24,9⟩
private def box77537a1 := curve77537a1.asBox
private theorem pass77537a1 : window curve77537a1 box77537a1 qs29 0 10=true := by decide +kernel
private theorem no77537a1 {u v:ℤ} : ¬ Parameters curve77537a1 u v := by
  apply misses (b:=box77537a1) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤9 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77537a1
private def shape77537o1 : Shape 77537:=doubleShape curve77537a0 curve77537a1 17 4561 (by norm_num) (by norm_num) (by decide) (by decide) (by decide) rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) no77537a0 no77537a1
theorem viaConic77537 : PowerfulEuclid.Cube.Primitive.SquareGoal 77537:=squareGoal (by decide +kernel) (clearNorm 77537 17 (by norm_num) (by decide) (by decide) [shape77537o0,shape77537o1] (by decide +kernel))
private def curve77569a0 : Chart := ⟨77569,20443472,6985215,2991059405705430891,12846829281070846,13503926274197027304470,744368020813593173,3197117672567749,-16116193,-54160814402513060848291843204,13944909,46863898205297864380309453909,285208,13,12⟩
private def box77569a0 := curve77569a0.asBox
private theorem pass77569a0 : window curve77569a0 box77569a0 qs29 0 13=true := by decide +kernel
private theorem no77569a0 {u v:ℤ} : ¬ Parameters curve77569a0 u v := by
  apply misses (b:=box77569a0) (by decide +kernel) (by decide +kernel) rfl
  intro n hV i hi co sq
  change n≤12 at hV
  exact window_sound primes29 (by omega) (by omega) hi co sq pass77569a0
private def shape77569o0 : Shape 77569:=primeShape curve77569a0 (by
  constructor
  · change Nat.Prime 77569;norm_num
  · decide +kernel) no77569a0
theorem viaConic77569 : PowerfulEuclid.Cube.Primitive.SquareGoal 77569:=squareGoal (by decide +kernel) (clearNorm 77569 77569 (by norm_num) (by decide) (by decide) [shape77569o0] (by decide +kernel))
private def ws : Array ℕ:=#[3,127,5,3,0,0,3,5,0,3,13,0,3,109,11,3,7,5,3,0,0,3,5,7,3,11,0,3,0,0,3,0]
private def accepted : List ℕ:=[77137,77153,77201,77249,77377,77393,77489,77521,77537,77569]
private theorem casesOk : ∀ i : Fin 32, let d:=16*(4817+i.val)+1; let w:=ws[i.val]!; d∈accepted ∨ w.Prime ∧ w∣d ∧ (w%8≠1 ∨ w*w∣d) := by decide +kernel
theorem conicRange4817 {b : ℕ} (lo : 77073≤b) (hi : b<77585) (mod : b%16=1) (sq : Squarefree b) (allowed : ∀ p∈b.primeFactors,p%8=1) (size : b.primeFactors.card≤2) : SquareGoal b := by
  let i : Fin 32:=⟨b/16-4817,by omega⟩
  have eq : 16*(4817+i.val)+1=b:=by dsimp [i];omega
  have h:=casesOk i
  dsimp only at h
  rw [eq] at h
  have mem : b∈accepted:=by
    rcases h with h|⟨pr,dv,bad|bad⟩
    · exact h
    · exact (bad (allowed _ (Nat.mem_primeFactors.mpr ⟨pr,dv,by omega⟩))).elim
    · exact ((Nat.squarefree_iff_prime_squarefree.mp sq _ pr) bad).elim
  simp only [accepted,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact viaConic77137
  · exact viaConic77153
  · exact viaConic77201
  · exact viaConic77249
  · exact viaConic77377
  · exact viaConic77393
  · exact viaConic77489
  · exact viaConic77521
  · exact viaConic77537
  · exact viaConic77569
#print axioms conicRange4817
end PrimeQuartic191889.AllSmall
