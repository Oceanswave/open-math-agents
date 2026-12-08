import EvenTwistSymbols
namespace PowerfulEuclid.TwistSymbols

structure SelectedEquations (x:ℕ→ℚ):Prop where
  S0 : (1:ℚ)*x 0+(1:ℚ)*x 64=0
  R0 : (1:ℚ)*x 0+(1:ℚ)*x 63+(1:ℚ)*x 64=0
  S1 : (1:ℚ)*x 1+(1:ℚ)*x 63=0
  R1 : (1:ℚ)*x 1+(1:ℚ)*x 62+(1:ℚ)*x 95=0
  S2 : (1:ℚ)*x 2+(1:ℚ)*x 95=0
  R2 : (1:ℚ)*x 2+(1:ℚ)*x 21+(1:ℚ)*x 85=0
  S3 : (1:ℚ)*x 3+(1:ℚ)*x 21=0
  R3 : (1:ℚ)*x 3+(1:ℚ)*x 20+(1:ℚ)*x 94=0
  plus3 : (1:ℚ)*x 3+(-1:ℚ)*x 61=0
  S4 : (1:ℚ)*x 4+(1:ℚ)*x 94=0
  R4 : (1:ℚ)*x 4+(1:ℚ)*x 51+(1:ℚ)*x 70=0
  plus4 : (1:ℚ)*x 4+(-1:ℚ)*x 60=0
  S5 : (1:ℚ)*x 5+(1:ℚ)*x 51=0
  R5 : (1:ℚ)*x 5+(1:ℚ)*x 50+(1:ℚ)*x 93=0
  plus5 : (1:ℚ)*x 5+(-1:ℚ)*x 59=0
  S6 : (1:ℚ)*x 6+(1:ℚ)*x 93=0
  R6 : (1:ℚ)*x 6+(1:ℚ)*x 9+(1:ℚ)*x 91=0
  plus6 : (1:ℚ)*x 6+(-1:ℚ)*x 58=0
  S7 : (1:ℚ)*x 7+(1:ℚ)*x 9=0
  R7 : (1:ℚ)*x 7+(1:ℚ)*x 8+(1:ℚ)*x 92=0
  plus7 : (1:ℚ)*x 7+(-1:ℚ)*x 57=0
  S8 : (1:ℚ)*x 8+(1:ℚ)*x 92=0
  plus8 : (1:ℚ)*x 8+(-1:ℚ)*x 56=0
  plus9 : (1:ℚ)*x 9+(-1:ℚ)*x 55=0
  S10 : (1:ℚ)*x 10+(1:ℚ)*x 91=0
  R10 : (1:ℚ)*x 10+(1:ℚ)*x 29+(1:ℚ)*x 81=0
  plus10 : (1:ℚ)*x 10+(-1:ℚ)*x 54=0
  S11 : (1:ℚ)*x 11+(1:ℚ)*x 29=0
  R11 : (1:ℚ)*x 11+(1:ℚ)*x 28+(1:ℚ)*x 90=0
  plus11 : (1:ℚ)*x 11+(-1:ℚ)*x 53=0
  S12 : (1:ℚ)*x 12+(1:ℚ)*x 90=0
  R12 : (1:ℚ)*x 12+(1:ℚ)*x 59+(1:ℚ)*x 66=0
  plus12 : (1:ℚ)*x 12+(-1:ℚ)*x 52=0
  S13 : (1:ℚ)*x 13+(1:ℚ)*x 59=0
  R13 : (1:ℚ)*x 13+(1:ℚ)*x 58+(1:ℚ)*x 89=0
  S14 : (1:ℚ)*x 14+(1:ℚ)*x 89=0
  R14 : (1:ℚ)*x 14+(1:ℚ)*x 17+(1:ℚ)*x 87=0
  S15 : (1:ℚ)*x 15+(1:ℚ)*x 17=0
  R15 : (1:ℚ)*x 15+(1:ℚ)*x 16+(1:ℚ)*x 88=0
  plus15 : (1:ℚ)*x 15+(-1:ℚ)*x 49=0
  S16 : (1:ℚ)*x 16+(1:ℚ)*x 88=0
  plus16 : (1:ℚ)*x 16+(-1:ℚ)*x 48=0
  plus17 : (1:ℚ)*x 17+(-1:ℚ)*x 47=0
  S18 : (1:ℚ)*x 18+(1:ℚ)*x 87=0
  R18 : (1:ℚ)*x 18+(1:ℚ)*x 37+(1:ℚ)*x 77=0
  plus18 : (1:ℚ)*x 18+(-1:ℚ)*x 46=0
  S19 : (1:ℚ)*x 19+(1:ℚ)*x 37=0
  R19 : (1:ℚ)*x 19+(1:ℚ)*x 36+(1:ℚ)*x 86=0
  plus19 : (1:ℚ)*x 19+(-1:ℚ)*x 45=0
  S20 : (1:ℚ)*x 20+(1:ℚ)*x 86=0
  plus20 : (1:ℚ)*x 20+(-1:ℚ)*x 44=0
  plus21 : (1:ℚ)*x 21+(-1:ℚ)*x 43=0
  S22 : (1:ℚ)*x 22+(1:ℚ)*x 85=0
  R22 : (1:ℚ)*x 22+(1:ℚ)*x 25+(1:ℚ)*x 83=0
  plus22 : (1:ℚ)*x 22+(-1:ℚ)*x 42=0
  S23 : (1:ℚ)*x 23+(1:ℚ)*x 25=0
  R23 : (1:ℚ)*x 23+(1:ℚ)*x 24+(1:ℚ)*x 84=0
  plus23 : (1:ℚ)*x 23+(-1:ℚ)*x 41=0
  S24 : (1:ℚ)*x 24+(1:ℚ)*x 84=0
  plus24 : (1:ℚ)*x 24+(-1:ℚ)*x 40=0
  plus25 : (1:ℚ)*x 25+(-1:ℚ)*x 39=0
  S26 : (1:ℚ)*x 26+(1:ℚ)*x 83=0
  R26 : (1:ℚ)*x 26+(1:ℚ)*x 45+(1:ℚ)*x 73=0
  plus26 : (1:ℚ)*x 26+(-1:ℚ)*x 38=0
  S27 : (1:ℚ)*x 27+(1:ℚ)*x 45=0
  R27 : (1:ℚ)*x 27+(1:ℚ)*x 44+(1:ℚ)*x 82=0
  S28 : (1:ℚ)*x 28+(1:ℚ)*x 82=0
  plus29 : (1:ℚ)*x 29+(-1:ℚ)*x 35=0
  S30 : (1:ℚ)*x 30+(1:ℚ)*x 81=0
  R30 : (1:ℚ)*x 30+(1:ℚ)*x 33+(1:ℚ)*x 79=0
  plus30 : (1:ℚ)*x 30+(-1:ℚ)*x 34=0
  S31 : (1:ℚ)*x 31+(1:ℚ)*x 33=0
  R31 : (1:ℚ)*x 31+(1:ℚ)*x 32+(1:ℚ)*x 80=0
  plus31 : (1:ℚ)*x 31+(-1:ℚ)*x 33=0
  R34 : (1:ℚ)*x 34+(1:ℚ)*x 53+(1:ℚ)*x 69=0
  R35 : (1:ℚ)*x 35+(1:ℚ)*x 52+(1:ℚ)*x 78=0
  S38 : (1:ℚ)*x 38+(1:ℚ)*x 77=0
  R38 : (1:ℚ)*x 38+(1:ℚ)*x 41+(1:ℚ)*x 75=0
  R39 : (1:ℚ)*x 39+(1:ℚ)*x 40+(1:ℚ)*x 76=0
  R42 : (1:ℚ)*x 42+(1:ℚ)*x 61+(1:ℚ)*x 65=0
  R43 : (1:ℚ)*x 43+(1:ℚ)*x 60+(1:ℚ)*x 74=0
  R46 : (1:ℚ)*x 46+(1:ℚ)*x 49+(1:ℚ)*x 71=0
  R47 : (1:ℚ)*x 47+(1:ℚ)*x 48+(1:ℚ)*x 72=0
  S52 : (1:ℚ)*x 52+(1:ℚ)*x 70=0
  R54 : (1:ℚ)*x 54+(1:ℚ)*x 57+(1:ℚ)*x 67=0
  R55 : (1:ℚ)*x 55+(1:ℚ)*x 56+(1:ℚ)*x 68=0
  T30 : (4:ℚ)*x 0+(1:ℚ)*x 21+(1:ℚ)*x 43+(1:ℚ)*x 63=0
  T32 : (1:ℚ)*x 21+(1:ℚ)*x 43+(-1:ℚ)*x 67+(-1:ℚ)*x 93+(-2:ℚ)*x 95=0
  T34 : (1:ℚ)*x 21+(-1:ℚ)*x 26+(1:ℚ)*x 43+(-1:ℚ)*x 63+(-2:ℚ)*x 66+(-1:ℚ)*x 82+(-1:ℚ)*x 90+(-1:ℚ)*x 95=0
  T38 : (1:ℚ)*x 21+(-2:ℚ)*x 22+(-1:ℚ)*x 27+(-4:ℚ)*x 84+(-2:ℚ)*x 95=0
  T316 : (1:ℚ)*x 21+(-1:ℚ)*x 22+(-1:ℚ)*x 46+(-1:ℚ)*x 51+(-4:ℚ)*x 72+(-1:ℚ)*x 83+(-1:ℚ)*x 95=0
  T324 : (-1:ℚ)*x 6+(-1:ℚ)*x 11+(1:ℚ)*x 21+(-1:ℚ)*x 22+(-1:ℚ)*x 71+(-4:ℚ)*x 92+(-1:ℚ)*x 95=0
  T332 : (1:ℚ)*x 21+(-1:ℚ)*x 22+(-1:ℚ)*x 30+(-1:ℚ)*x 35+(-4:ℚ)*x 80+(-1:ℚ)*x 91+(-1:ℚ)*x 95=0
  T50 : (4:ℚ)*x 0+(1:ℚ)*x 13+(1:ℚ)*x 26+(1:ℚ)*x 38+(1:ℚ)*x 51+(2:ℚ)*x 63+(1:ℚ)*x 65+(1:ℚ)*x 95=0
  T52 : (-2:ℚ)*x 2+(1:ℚ)*x 13+(-1:ℚ)*x 21+(1:ℚ)*x 26+(1:ℚ)*x 38+(-1:ℚ)*x 43+(1:ℚ)*x 51+(1:ℚ)*x 65+(-1:ℚ)*x 69+(-1:ℚ)*x 73+(-1:ℚ)*x 87+(-1:ℚ)*x 91+(-1:ℚ)*x 95=0
  origin : (-2:ℚ)+(1:ℚ)*x 0=0

theorem table_satisfies:SelectedEquations (fun j=>(manin[j]!:ℚ)):=by
  constructor <;> decide +kernel

set_option maxHeartbeats 7000000 in
theorem normalized_symbol_unique {x:ℕ→ℚ} (h:SelectedEquations x) (i:ℕ) (fit:i<96):x i=(manin[i]!:ℚ):=by
  have e0:(1:ℚ)*x 63=0:=by linear_combination h.R0-(1:ℚ)*h.S0
  have e1:(4:ℚ)*x 0+(1:ℚ)*x 21+(1:ℚ)*x 43=0:=by linear_combination h.T30-(1:ℚ)*e0
  have e2:(1:ℚ)*x 21+(-1:ℚ)*x 26+(1:ℚ)*x 43+(-2:ℚ)*x 66+(-1:ℚ)*x 82+(-1:ℚ)*x 90+(-1:ℚ)*x 95=0:=by linear_combination h.T34-(-1:ℚ)*e0
  have e3:(4:ℚ)*x 0+(1:ℚ)*x 13+(1:ℚ)*x 26+(1:ℚ)*x 38+(1:ℚ)*x 51+(1:ℚ)*x 65+(1:ℚ)*x 95=0:=by linear_combination h.T50-(2:ℚ)*e0
  have e4:(1:ℚ)*x 10+(-1:ℚ)*x 11+(1:ℚ)*x 81=0:=by linear_combination h.R10-(1:ℚ)*h.S11
  have e5:(1:ℚ)*x 17+(1:ℚ)*x 87+(-1:ℚ)*x 89=0:=by linear_combination h.R14-(1:ℚ)*h.S14
  have e6:(1:ℚ)*x 15=0:=by linear_combination h.R15-(1:ℚ)*h.S16
  have e7:(1:ℚ)*x 17=0:=by linear_combination h.S15-(1:ℚ)*e6
  have e8:(-1:ℚ)*x 49=0:=by linear_combination h.plus15-(1:ℚ)*e6
  have e9:(1:ℚ)*x 46+(1:ℚ)*x 71=0:=by linear_combination h.R46-(-1:ℚ)*e8
  have e10:(-1:ℚ)*x 47=0:=by linear_combination h.plus17-(1:ℚ)*e7
  have e11:(1:ℚ)*x 87+(-1:ℚ)*x 89=0:=by linear_combination e5-(1:ℚ)*e7
  have e12:(1:ℚ)*x 48+(1:ℚ)*x 72=0:=by linear_combination h.R47-(-1:ℚ)*e10
  have e13:(1:ℚ)*x 13+(1:ℚ)*x 58+(1:ℚ)*x 87=0:=by linear_combination h.R13-(-1:ℚ)*e11
  have e14:(1:ℚ)*x 18+(1:ℚ)*x 71=0:=by linear_combination h.plus18-(-1:ℚ)*e9
  have e15:(-1:ℚ)*x 6+(-1:ℚ)*x 11+(1:ℚ)*x 18+(1:ℚ)*x 21+(-1:ℚ)*x 22+(-4:ℚ)*x 92+(-1:ℚ)*x 95=0:=by linear_combination h.T324-(-1:ℚ)*e14
  have e16:(-1:ℚ)*x 37+(-1:ℚ)*x 45=0:=by linear_combination h.plus19-(1:ℚ)*h.S19
  have e17:(1:ℚ)*x 18+(-1:ℚ)*x 45+(1:ℚ)*x 77=0:=by linear_combination h.R18-(-1:ℚ)*e16
  have e18:(1:ℚ)*x 2+(1:ℚ)*x 21+(-1:ℚ)*x 22=0:=by linear_combination h.R2-(1:ℚ)*h.S22
  have e19:(1:ℚ)*x 24+(-1:ℚ)*x 25+(1:ℚ)*x 84=0:=by linear_combination h.R23-(1:ℚ)*h.S23
  have e20:(-1:ℚ)*x 25=0:=by linear_combination e19-(1:ℚ)*h.S24
  have e21:(1:ℚ)*x 22+(1:ℚ)*x 83=0:=by linear_combination h.R22-(-1:ℚ)*e20
  have e22:(-1:ℚ)*x 22+(1:ℚ)*x 26=0:=by linear_combination h.S26-(1:ℚ)*e21
  have e23:(1:ℚ)*x 44+(-1:ℚ)*x 45+(1:ℚ)*x 82=0:=by linear_combination h.R27-(1:ℚ)*h.S27
  have e24:(1:ℚ)*x 11+(-1:ℚ)*x 82+(1:ℚ)*x 90=0:=by linear_combination h.R11-(1:ℚ)*h.S28
  have e25:(-1:ℚ)*x 34+(-1:ℚ)*x 81=0:=by linear_combination h.plus30-(1:ℚ)*h.S30
  have e26:(1:ℚ)*x 53+(1:ℚ)*x 69+(-1:ℚ)*x 81=0:=by linear_combination h.R34-(-1:ℚ)*e25
  have e27:(-2:ℚ)*x 33=0:=by linear_combination h.plus31-(1:ℚ)*h.S31
  have e28:(1:ℚ)*x 18+(-1:ℚ)*x 38+(-1:ℚ)*x 45=0:=by linear_combination e17-(1:ℚ)*h.S38
  have e29:(1:ℚ)*x 51+(1:ℚ)*x 70+(-1:ℚ)*x 94=0:=by linear_combination h.R4-(1:ℚ)*h.S4
  have e30:(-1:ℚ)*x 51+(-1:ℚ)*x 59=0:=by linear_combination h.plus5-(1:ℚ)*h.S5
  have e31:(1:ℚ)*x 12+(1:ℚ)*x 70=0:=by linear_combination h.plus12-(-1:ℚ)*h.S52
  have e32:(-1:ℚ)*x 12+(1:ℚ)*x 51+(-1:ℚ)*x 94=0:=by linear_combination e29-(1:ℚ)*e31
  have e33:(1:ℚ)*x 6+(1:ℚ)*x 21+(1:ℚ)*x 43+(-1:ℚ)*x 67+(-2:ℚ)*x 95=0:=by linear_combination h.T32-(-1:ℚ)*h.S6
  have e34:(1:ℚ)*x 6+(-1:ℚ)*x 7+(1:ℚ)*x 91=0:=by linear_combination h.R6-(1:ℚ)*h.S7
  have e35:(1:ℚ)*x 7=0:=by linear_combination h.R7-(1:ℚ)*h.S8
  have e36:(-1:ℚ)*x 57=0:=by linear_combination h.plus7-(1:ℚ)*e35
  have e37:(1:ℚ)*x 6+(1:ℚ)*x 91=0:=by linear_combination e34-(-1:ℚ)*e35
  have e38:(1:ℚ)*x 54+(1:ℚ)*x 67=0:=by linear_combination h.R54-(-1:ℚ)*e36
  have e39:(1:ℚ)*x 10+(1:ℚ)*x 67=0:=by linear_combination h.plus10-(-1:ℚ)*e38
  have e40:(1:ℚ)*x 6+(1:ℚ)*x 10+(1:ℚ)*x 21+(1:ℚ)*x 43+(-2:ℚ)*x 95=0:=by linear_combination e33-(-1:ℚ)*e39
  have e41:(-1:ℚ)*x 38+(-1:ℚ)*x 45+(-1:ℚ)*x 87=0:=by linear_combination e28-(1:ℚ)*h.S18
  have e42:(1:ℚ)*x 11+(1:ℚ)*x 69+(-1:ℚ)*x 81=0:=by linear_combination e26-(-1:ℚ)*h.plus11
  have e43:(1:ℚ)*x 3+(1:ℚ)*x 44+(1:ℚ)*x 94=0:=by linear_combination h.R3-(1:ℚ)*h.plus20
  have e44:(1:ℚ)*x 22+(1:ℚ)*x 61+(1:ℚ)*x 65=0:=by linear_combination h.R42-(-1:ℚ)*h.plus22
  have e45:(1:ℚ)*x 3+(1:ℚ)*x 22+(1:ℚ)*x 65=0:=by linear_combination e44-(-1:ℚ)*h.plus3
  have e46:(1:ℚ)*x 6+(1:ℚ)*x 13+(1:ℚ)*x 87=0:=by linear_combination e13-(-1:ℚ)*h.plus6
  have e47:(1:ℚ)*x 2+(1:ℚ)*x 21+(-1:ℚ)*x 26=0:=by linear_combination e18-(1:ℚ)*e22
  have e48:(1:ℚ)*x 3+(1:ℚ)*x 26+(1:ℚ)*x 65=0:=by linear_combination e45-(-1:ℚ)*e22
  have e49:(1:ℚ)*x 12+(-1:ℚ)*x 51+(1:ℚ)*x 66=0:=by linear_combination h.R12-(-1:ℚ)*e30
  have e50:(1:ℚ)*x 13+(-1:ℚ)*x 51=0:=by linear_combination h.S13-(-1:ℚ)*e30
  have e51:(1:ℚ)*x 10+(1:ℚ)*x 21+(1:ℚ)*x 43+(-1:ℚ)*x 91+(-2:ℚ)*x 95=0:=by linear_combination e40-(1:ℚ)*e37
  have e52:(1:ℚ)*x 13+(1:ℚ)*x 87+(-1:ℚ)*x 91=0:=by linear_combination e46-(1:ℚ)*e37
  have e53:(-1:ℚ)*x 11+(1:ℚ)*x 81+(-1:ℚ)*x 91=0:=by linear_combination e4-(1:ℚ)*h.S10
  have e54:(1:ℚ)*x 21+(1:ℚ)*x 43+(-2:ℚ)*x 91+(-2:ℚ)*x 95=0:=by linear_combination e51-(1:ℚ)*h.S10
  have e55:(1:ℚ)*x 51+(1:ℚ)*x 90+(-1:ℚ)*x 94=0:=by linear_combination e32-(-1:ℚ)*h.S12
  have e56:(-1:ℚ)*x 51+(1:ℚ)*x 66+(-1:ℚ)*x 90=0:=by linear_combination e49-(1:ℚ)*h.S12
  have e57:(1:ℚ)*x 13+(-1:ℚ)*x 21+(1:ℚ)*x 26+(1:ℚ)*x 38+(-1:ℚ)*x 43+(1:ℚ)*x 51+(1:ℚ)*x 65+(-1:ℚ)*x 69+(-1:ℚ)*x 73+(-1:ℚ)*x 87+(-1:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination h.T52-(-2:ℚ)*h.S2
  have e58:(1:ℚ)*x 21+(-1:ℚ)*x 26+(-1:ℚ)*x 95=0:=by linear_combination e47-(1:ℚ)*h.S2
  have e59:(-1:ℚ)*x 21+(1:ℚ)*x 44+(1:ℚ)*x 94=0:=by linear_combination e43-(1:ℚ)*h.S3
  have e60:(-1:ℚ)*x 21+(1:ℚ)*x 26+(1:ℚ)*x 65=0:=by linear_combination e48-(1:ℚ)*h.S3
  have e61:(8:ℚ)+(1:ℚ)*x 21+(1:ℚ)*x 43=0:=by linear_combination e1-(4:ℚ)*h.origin
  have e62:(8:ℚ)+(1:ℚ)*x 13+(1:ℚ)*x 26+(1:ℚ)*x 38+(1:ℚ)*x 51+(1:ℚ)*x 65+(1:ℚ)*x 95=0:=by linear_combination e3-(4:ℚ)*h.origin
  have e63:(-1:ℚ)*x 21+(1:ℚ)*x 45+(-1:ℚ)*x 82+(1:ℚ)*x 94=0:=by linear_combination e59-(1:ℚ)*e23
  have e64:(1:ℚ)*x 11+(1:ℚ)*x 13+(-1:ℚ)*x 21+(1:ℚ)*x 26+(1:ℚ)*x 38+(-1:ℚ)*x 43+(1:ℚ)*x 51+(1:ℚ)*x 65+(-1:ℚ)*x 73+(-1:ℚ)*x 81+(-1:ℚ)*x 87+(-1:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination e57-(-1:ℚ)*e42
  have e65:(1:ℚ)*x 13+(-1:ℚ)*x 21+(1:ℚ)*x 26+(1:ℚ)*x 38+(-1:ℚ)*x 43+(1:ℚ)*x 51+(1:ℚ)*x 65+(-1:ℚ)*x 73+(-1:ℚ)*x 87+(-2:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination e64-(-1:ℚ)*e53
  have e66:(-1:ℚ)*x 21+(1:ℚ)*x 45+(1:ℚ)*x 51+(-1:ℚ)*x 82+(1:ℚ)*x 90=0:=by linear_combination e63-(-1:ℚ)*e55
  have e67:(1:ℚ)*x 21+(-1:ℚ)*x 26+(1:ℚ)*x 43+(-2:ℚ)*x 51+(-1:ℚ)*x 82+(-3:ℚ)*x 90+(-1:ℚ)*x 95=0:=by linear_combination e2-(-2:ℚ)*e56
  have e68:(1:ℚ)*x 13+(-1:ℚ)*x 21+(2:ℚ)*x 26+(1:ℚ)*x 38+(-1:ℚ)*x 43+(1:ℚ)*x 45+(1:ℚ)*x 51+(1:ℚ)*x 65+(-1:ℚ)*x 87+(-2:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination e65-(-1:ℚ)*h.R26
  have e69:(1:ℚ)*x 51+(1:ℚ)*x 87+(-1:ℚ)*x 91=0:=by linear_combination e52-(1:ℚ)*e50
  have e70:(8:ℚ)+(1:ℚ)*x 26+(1:ℚ)*x 38+(2:ℚ)*x 51+(1:ℚ)*x 65+(1:ℚ)*x 95=0:=by linear_combination e62-(1:ℚ)*e50
  have e71:(-1:ℚ)*x 21+(2:ℚ)*x 26+(1:ℚ)*x 38+(-1:ℚ)*x 43+(1:ℚ)*x 45+(2:ℚ)*x 51+(1:ℚ)*x 65+(-1:ℚ)*x 87+(-2:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination e68-(1:ℚ)*e50
  have e72:(-1:ℚ)*x 26+(-1:ℚ)*x 45+(-1:ℚ)*x 87=0:=by linear_combination e41-(1:ℚ)*h.plus26
  have e73:(8:ℚ)+(2:ℚ)*x 26+(2:ℚ)*x 51+(1:ℚ)*x 65+(1:ℚ)*x 95=0:=by linear_combination e70-(-1:ℚ)*h.plus26
  have e74:(-1:ℚ)*x 21+(3:ℚ)*x 26+(-1:ℚ)*x 43+(1:ℚ)*x 45+(2:ℚ)*x 51+(1:ℚ)*x 65+(-1:ℚ)*x 87+(-2:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination e71-(-1:ℚ)*h.plus26
  have e75:(2:ℚ)*x 21+(-2:ℚ)*x 91+(-2:ℚ)*x 95=0:=by linear_combination e54-(-1:ℚ)*h.plus21
  have e76:(8:ℚ)+(2:ℚ)*x 21=0:=by linear_combination e61-(-1:ℚ)*h.plus21
  have e77:(2:ℚ)*x 21+(-1:ℚ)*x 26+(-2:ℚ)*x 51+(-1:ℚ)*x 82+(-3:ℚ)*x 90+(-1:ℚ)*x 95=0:=by linear_combination e67-(-1:ℚ)*h.plus21
  have e78:(-2:ℚ)*x 21+(3:ℚ)*x 26+(1:ℚ)*x 45+(2:ℚ)*x 51+(1:ℚ)*x 65+(-1:ℚ)*x 87+(-2:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination e74-(1:ℚ)*h.plus21
  have e79:(8:ℚ)+(1:ℚ)*x 21+(1:ℚ)*x 26+(2:ℚ)*x 51+(1:ℚ)*x 95=0:=by linear_combination e73-(1:ℚ)*e60
  have e80:(-1:ℚ)*x 21+(2:ℚ)*x 26+(1:ℚ)*x 45+(2:ℚ)*x 51+(-1:ℚ)*x 87+(-2:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination e78-(1:ℚ)*e60
  have e81:(-1:ℚ)*x 26+(-1:ℚ)*x 45+(1:ℚ)*x 51+(-1:ℚ)*x 91=0:=by linear_combination e72-(-1:ℚ)*e69
  have e82:(-1:ℚ)*x 21+(2:ℚ)*x 26+(1:ℚ)*x 45+(3:ℚ)*x 51+(-3:ℚ)*x 91+(1:ℚ)*x 95=0:=by linear_combination e80-(-1:ℚ)*e69
  have e83:(-1:ℚ)*x 21+(-1:ℚ)*x 26+(-1:ℚ)*x 45+(1:ℚ)*x 51+(1:ℚ)*x 95=0:=by linear_combination e81-((1:ℚ)/2)*e75
  have e84:(-4:ℚ)*x 21+(2:ℚ)*x 26+(1:ℚ)*x 45+(3:ℚ)*x 51+(4:ℚ)*x 95=0:=by linear_combination e82-((3:ℚ)/2)*e75
  have e85:(3:ℚ)*x 21+(-1:ℚ)*x 26+(-1:ℚ)*x 45+(-3:ℚ)*x 51+(-4:ℚ)*x 90+(-1:ℚ)*x 95=0:=by linear_combination e77-(1:ℚ)*e66
  have e86:(-4:ℚ)+(-1:ℚ)*x 26+(-1:ℚ)*x 95=0:=by linear_combination e58-((1:ℚ)/2)*e76
  have e87:(4:ℚ)+(1:ℚ)*x 26+(2:ℚ)*x 51+(1:ℚ)*x 95=0:=by linear_combination e79-((1:ℚ)/2)*e76
  have e88:(4:ℚ)+(-1:ℚ)*x 26+(-1:ℚ)*x 45+(1:ℚ)*x 51+(1:ℚ)*x 95=0:=by linear_combination e83-((-1:ℚ)/2)*e76
  have e89:(16:ℚ)+(2:ℚ)*x 26+(1:ℚ)*x 45+(3:ℚ)*x 51+(4:ℚ)*x 95=0:=by linear_combination e84-(-2:ℚ)*e76
  have e90:(20:ℚ)+(1:ℚ)*x 26+(4:ℚ)*x 51+(5:ℚ)*x 95=0:=by linear_combination e89-(-1:ℚ)*e88
  have e91:(12:ℚ)+(-1:ℚ)*x 26+(3:ℚ)*x 95=0:=by linear_combination e90-(2:ℚ)*e87
  have e92:(16:ℚ)+(4:ℚ)*x 95=0:=by linear_combination e91-(1:ℚ)*e86
  have z95:x 95=-4:=by linarith only [e92]
  have z26:x 26=0:=by linarith only [e86,z95]
  have z51:x 51=0:=by linarith only [e87,z95,z26]
  have z45:x 45=0:=by linarith only [e88,z26,z51,z95]
  have z21:x 21=-4:=by linarith only [e76]
  have z90:x 90=-2:=by linarith only [e85,z21,z95,z26,z51,z45]
  have z82:x 82=2:=by linarith only [e66,z21,z45,z51,z90]
  have z91:x 91=0:=by linarith only [e75,z21,z95]
  have z87:x 87=0:=by linarith only [e69,z91,z51]
  have z65:x 65=-4:=by linarith only [e60,z26,z21]
  have z43:x 43=-4:=by linarith only [h.plus21,z21]
  have z38:x 38=0:=by linarith only [h.plus26,z26]
  have z13:x 13=0:=by linarith only [e50,z51]
  have z73:x 73=0:=by linarith only [h.R26,z26,z45]
  have z66:x 66=-2:=by linarith only [e56,z51,z90]
  have z94:x 94=-2:=by linarith only [e55,z51,z90]
  have z11:x 11=4:=by linarith only [e24,z90,z82]
  have z81:x 81=4:=by linarith only [e53,z11,z91]
  have z69:x 69=0:=by linarith only [e42,z81,z11]
  have z44:x 44=-2:=by linarith only [e23,z82,z45]
  have z0:x 0=2:=by linarith only [h.origin]
  have z3:x 3=4:=by linarith only [h.S3,z21]
  have z2:x 2=4:=by linarith only [h.S2,z95]
  have z12:x 12=2:=by linarith only [h.S12,z90]
  have z10:x 10=0:=by linarith only [h.S10,z91]
  have z6:x 6=0:=by linarith only [e37,z91]
  have z59:x 59=0:=by linarith only [e30,z51]
  have z22:x 22=0:=by linarith only [e22,z26]
  have z58:x 58=0:=by linarith only [h.plus6,z6]
  have z61:x 61=4:=by linarith only [h.plus3,z3]
  have z42:x 42=0:=by linarith only [h.plus22,z22]
  have z20:x 20=-2:=by linarith only [h.plus20,z44]
  have z53:x 53=4:=by linarith only [h.plus11,z11]
  have z18:x 18=0:=by linarith only [h.S18,z87]
  have z67:x 67=0:=by linarith only [e39,z10]
  have z54:x 54=0:=by linarith only [e38,z67]
  have z92:x 92=-1:=by linarith only [e15,z21,z95,z22,z11,z6,z18]
  have z57:x 57=0:=by linarith only [e36]
  have z7:x 7=0:=by linarith only [e35]
  have z8:x 8=1:=by linarith only [h.S8,z92]
  have z9:x 9=0:=by linarith only [h.S7,z7]
  have z93:x 93=0:=by linarith only [h.S6,z6]
  have z70:x 70=-2:=by linarith only [e31,z12]
  have z52:x 52=2:=by linarith only [h.S52,z70]
  have z5:x 5=0:=by linarith only [h.S5,z51]
  have z4:x 4=2:=by linarith only [h.S4,z94]
  have z77:x 77=0:=by linarith only [h.S38,z38]
  have z33:x 33=0:=by linarith only [e27]
  have z31:x 31=0:=by linarith only [h.S31,z33]
  have z34:x 34=-4:=by linarith only [e25,z81]
  have z30:x 30=-4:=by linarith only [h.S30,z81]
  have z28:x 28=-2:=by linarith only [h.S28,z82]
  have z27:x 27=0:=by linarith only [h.S27,z45]
  have z83:x 83=0:=by linarith only [e21,z22]
  have z84:x 84=1:=by linarith only [h.T38,z21,z95,z22,z27]
  have z25:x 25=0:=by linarith only [e20]
  have z24:x 24=-1:=by linarith only [h.S24,z84]
  have z23:x 23=0:=by linarith only [h.S23,z25]
  have z85:x 85=0:=by linarith only [h.S22,z22]
  have z37:x 37=0:=by linarith only [e16,z45]
  have z19:x 19=0:=by linarith only [h.S19,z37]
  have z71:x 71=0:=by linarith only [e14,z18]
  have z46:x 46=0:=by linarith only [e9,z71]
  have z89:x 89=0:=by linarith only [e11,z87]
  have z72:x 72=0:=by linarith only [h.T316,z21,z95,z22,z83,z46,z51]
  have z48:x 48=0:=by linarith only [e12,z72]
  have z16:x 16=0:=by linarith only [h.plus16,z48]
  have z47:x 47=0:=by linarith only [e10]
  have z17:x 17=0:=by linarith only [e7]
  have z49:x 49=0:=by linarith only [e8]
  have z15:x 15=0:=by linarith only [e6]
  have z88:x 88=0:=by linarith only [h.S16,z16]
  have z14:x 14=0:=by linarith only [h.S14,z89]
  have z29:x 29=-4:=by linarith only [h.S11,z11]
  have z63:x 63=0:=by linarith only [e0]
  have z64:x 64=-2:=by linarith only [h.S0,z0]
  have z35:x 35=-4:=by linarith only [h.plus29,z29]
  have z80:x 80=2:=by linarith only [h.T332,z21,z95,z22,z35,z91,z30]
  have z55:x 55=0:=by linarith only [h.plus9,z9]
  have z56:x 56=1:=by linarith only [h.plus8,z8]
  have z68:x 68=-1:=by linarith only [h.R55,z55,z56]
  have z50:x 50=0:=by linarith only [h.R5,z5,z93]
  have z60:x 60=2:=by linarith only [h.plus4,z4]
  have z74:x 74=2:=by linarith only [h.R43,z43,z60]
  have z39:x 39=0:=by linarith only [h.plus25,z25]
  have z40:x 40=-1:=by linarith only [h.plus24,z24]
  have z76:x 76=1:=by linarith only [h.R39,z39,z40]
  have z41:x 41=0:=by linarith only [h.plus23,z23]
  have z75:x 75=0:=by linarith only [h.R38,z38,z41]
  have z78:x 78=2:=by linarith only [h.R35,z35,z52]
  have z32:x 32=-2:=by linarith only [h.R31,z31,z80]
  have z79:x 79=4:=by linarith only [h.R30,z30,z33]
  have z86:x 86=2:=by linarith only [h.S20,z20]
  have z36:x 36=-2:=by linarith only [h.R19,z19,z86]
  have z1:x 1=0:=by linarith only [h.S1,z63]
  have z62:x 62=4:=by linarith only [h.R1,z1,z95]
  interval_cases i
  · exact z0
  · exact z1
  · exact z2
  · exact z3
  · exact z4
  · exact z5
  · exact z6
  · exact z7
  · exact z8
  · exact z9
  · exact z10
  · exact z11
  · exact z12
  · exact z13
  · exact z14
  · exact z15
  · exact z16
  · exact z17
  · exact z18
  · exact z19
  · exact z20
  · exact z21
  · exact z22
  · exact z23
  · exact z24
  · exact z25
  · exact z26
  · exact z27
  · exact z28
  · exact z29
  · exact z30
  · exact z31
  · exact z32
  · exact z33
  · exact z34
  · exact z35
  · exact z36
  · exact z37
  · exact z38
  · exact z39
  · exact z40
  · exact z41
  · exact z42
  · exact z43
  · exact z44
  · exact z45
  · exact z46
  · exact z47
  · exact z48
  · exact z49
  · exact z50
  · exact z51
  · exact z52
  · exact z53
  · exact z54
  · exact z55
  · exact z56
  · exact z57
  · exact z58
  · exact z59
  · exact z60
  · exact z61
  · exact z62
  · exact z63
  · exact z64
  · exact z65
  · exact z66
  · exact z67
  · exact z68
  · exact z69
  · exact z70
  · exact z71
  · exact z72
  · exact z73
  · exact z74
  · exact z75
  · exact z76
  · exact z77
  · exact z78
  · exact z79
  · exact z80
  · exact z81
  · exact z82
  · exact z83
  · exact z84
  · exact z85
  · exact z86
  · exact z87
  · exact z88
  · exact z89
  · exact z90
  · exact z91
  · exact z92
  · exact z93
  · exact z94
  · exact z95
#print axioms table_satisfies
#print axioms normalized_symbol_unique
end PowerfulEuclid.TwistSymbols
