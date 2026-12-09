import NormalizedEvenSymbol
namespace PowerfulEuclid.TwistSymbols
structure ComplexRelations (s:ℂ) (x:ℕ→ℂ):Prop where
  S0 : (1:ℂ)*x 0+(1:ℂ)*x 64=0
  R0 : (1:ℂ)*x 0+(1:ℂ)*x 63+(1:ℂ)*x 64=0
  S1 : (1:ℂ)*x 1+(1:ℂ)*x 63=0
  R1 : (1:ℂ)*x 1+(1:ℂ)*x 62+(1:ℂ)*x 95=0
  S2 : (1:ℂ)*x 2+(1:ℂ)*x 95=0
  R2 : (1:ℂ)*x 2+(1:ℂ)*x 21+(1:ℂ)*x 85=0
  S3 : (1:ℂ)*x 3+(1:ℂ)*x 21=0
  R3 : (1:ℂ)*x 3+(1:ℂ)*x 20+(1:ℂ)*x 94=0
  plus3 : (1:ℂ)*x 3+(-1:ℂ)*x 61=0
  S4 : (1:ℂ)*x 4+(1:ℂ)*x 94=0
  R4 : (1:ℂ)*x 4+(1:ℂ)*x 51+(1:ℂ)*x 70=0
  plus4 : (1:ℂ)*x 4+(-1:ℂ)*x 60=0
  S5 : (1:ℂ)*x 5+(1:ℂ)*x 51=0
  R5 : (1:ℂ)*x 5+(1:ℂ)*x 50+(1:ℂ)*x 93=0
  plus5 : (1:ℂ)*x 5+(-1:ℂ)*x 59=0
  S6 : (1:ℂ)*x 6+(1:ℂ)*x 93=0
  R6 : (1:ℂ)*x 6+(1:ℂ)*x 9+(1:ℂ)*x 91=0
  plus6 : (1:ℂ)*x 6+(-1:ℂ)*x 58=0
  S7 : (1:ℂ)*x 7+(1:ℂ)*x 9=0
  R7 : (1:ℂ)*x 7+(1:ℂ)*x 8+(1:ℂ)*x 92=0
  plus7 : (1:ℂ)*x 7+(-1:ℂ)*x 57=0
  S8 : (1:ℂ)*x 8+(1:ℂ)*x 92=0
  plus8 : (1:ℂ)*x 8+(-1:ℂ)*x 56=0
  plus9 : (1:ℂ)*x 9+(-1:ℂ)*x 55=0
  S10 : (1:ℂ)*x 10+(1:ℂ)*x 91=0
  R10 : (1:ℂ)*x 10+(1:ℂ)*x 29+(1:ℂ)*x 81=0
  plus10 : (1:ℂ)*x 10+(-1:ℂ)*x 54=0
  S11 : (1:ℂ)*x 11+(1:ℂ)*x 29=0
  R11 : (1:ℂ)*x 11+(1:ℂ)*x 28+(1:ℂ)*x 90=0
  plus11 : (1:ℂ)*x 11+(-1:ℂ)*x 53=0
  S12 : (1:ℂ)*x 12+(1:ℂ)*x 90=0
  R12 : (1:ℂ)*x 12+(1:ℂ)*x 59+(1:ℂ)*x 66=0
  plus12 : (1:ℂ)*x 12+(-1:ℂ)*x 52=0
  S13 : (1:ℂ)*x 13+(1:ℂ)*x 59=0
  R13 : (1:ℂ)*x 13+(1:ℂ)*x 58+(1:ℂ)*x 89=0
  S14 : (1:ℂ)*x 14+(1:ℂ)*x 89=0
  R14 : (1:ℂ)*x 14+(1:ℂ)*x 17+(1:ℂ)*x 87=0
  S15 : (1:ℂ)*x 15+(1:ℂ)*x 17=0
  R15 : (1:ℂ)*x 15+(1:ℂ)*x 16+(1:ℂ)*x 88=0
  plus15 : (1:ℂ)*x 15+(-1:ℂ)*x 49=0
  S16 : (1:ℂ)*x 16+(1:ℂ)*x 88=0
  plus16 : (1:ℂ)*x 16+(-1:ℂ)*x 48=0
  plus17 : (1:ℂ)*x 17+(-1:ℂ)*x 47=0
  S18 : (1:ℂ)*x 18+(1:ℂ)*x 87=0
  R18 : (1:ℂ)*x 18+(1:ℂ)*x 37+(1:ℂ)*x 77=0
  plus18 : (1:ℂ)*x 18+(-1:ℂ)*x 46=0
  S19 : (1:ℂ)*x 19+(1:ℂ)*x 37=0
  R19 : (1:ℂ)*x 19+(1:ℂ)*x 36+(1:ℂ)*x 86=0
  plus19 : (1:ℂ)*x 19+(-1:ℂ)*x 45=0
  S20 : (1:ℂ)*x 20+(1:ℂ)*x 86=0
  plus20 : (1:ℂ)*x 20+(-1:ℂ)*x 44=0
  plus21 : (1:ℂ)*x 21+(-1:ℂ)*x 43=0
  S22 : (1:ℂ)*x 22+(1:ℂ)*x 85=0
  R22 : (1:ℂ)*x 22+(1:ℂ)*x 25+(1:ℂ)*x 83=0
  plus22 : (1:ℂ)*x 22+(-1:ℂ)*x 42=0
  S23 : (1:ℂ)*x 23+(1:ℂ)*x 25=0
  R23 : (1:ℂ)*x 23+(1:ℂ)*x 24+(1:ℂ)*x 84=0
  plus23 : (1:ℂ)*x 23+(-1:ℂ)*x 41=0
  S24 : (1:ℂ)*x 24+(1:ℂ)*x 84=0
  plus24 : (1:ℂ)*x 24+(-1:ℂ)*x 40=0
  plus25 : (1:ℂ)*x 25+(-1:ℂ)*x 39=0
  S26 : (1:ℂ)*x 26+(1:ℂ)*x 83=0
  R26 : (1:ℂ)*x 26+(1:ℂ)*x 45+(1:ℂ)*x 73=0
  plus26 : (1:ℂ)*x 26+(-1:ℂ)*x 38=0
  S27 : (1:ℂ)*x 27+(1:ℂ)*x 45=0
  R27 : (1:ℂ)*x 27+(1:ℂ)*x 44+(1:ℂ)*x 82=0
  S28 : (1:ℂ)*x 28+(1:ℂ)*x 82=0
  plus29 : (1:ℂ)*x 29+(-1:ℂ)*x 35=0
  S30 : (1:ℂ)*x 30+(1:ℂ)*x 81=0
  R30 : (1:ℂ)*x 30+(1:ℂ)*x 33+(1:ℂ)*x 79=0
  plus30 : (1:ℂ)*x 30+(-1:ℂ)*x 34=0
  S31 : (1:ℂ)*x 31+(1:ℂ)*x 33=0
  R31 : (1:ℂ)*x 31+(1:ℂ)*x 32+(1:ℂ)*x 80=0
  plus31 : (1:ℂ)*x 31+(-1:ℂ)*x 33=0
  R34 : (1:ℂ)*x 34+(1:ℂ)*x 53+(1:ℂ)*x 69=0
  R35 : (1:ℂ)*x 35+(1:ℂ)*x 52+(1:ℂ)*x 78=0
  S38 : (1:ℂ)*x 38+(1:ℂ)*x 77=0
  R38 : (1:ℂ)*x 38+(1:ℂ)*x 41+(1:ℂ)*x 75=0
  R39 : (1:ℂ)*x 39+(1:ℂ)*x 40+(1:ℂ)*x 76=0
  R42 : (1:ℂ)*x 42+(1:ℂ)*x 61+(1:ℂ)*x 65=0
  R43 : (1:ℂ)*x 43+(1:ℂ)*x 60+(1:ℂ)*x 74=0
  R46 : (1:ℂ)*x 46+(1:ℂ)*x 49+(1:ℂ)*x 71=0
  R47 : (1:ℂ)*x 47+(1:ℂ)*x 48+(1:ℂ)*x 72=0
  S52 : (1:ℂ)*x 52+(1:ℂ)*x 70=0
  R54 : (1:ℂ)*x 54+(1:ℂ)*x 57+(1:ℂ)*x 67=0
  R55 : (1:ℂ)*x 55+(1:ℂ)*x 56+(1:ℂ)*x 68=0
  T30 : (4:ℂ)*x 0+(1:ℂ)*x 21+(1:ℂ)*x 43+(1:ℂ)*x 63=0
  T32 : (1:ℂ)*x 21+(1:ℂ)*x 43+(-1:ℂ)*x 67+(-1:ℂ)*x 93+(-2:ℂ)*x 95=0
  T34 : (1:ℂ)*x 21+(-1:ℂ)*x 26+(1:ℂ)*x 43+(-1:ℂ)*x 63+(-2:ℂ)*x 66+(-1:ℂ)*x 82+(-1:ℂ)*x 90+(-1:ℂ)*x 95=0
  T38 : (1:ℂ)*x 21+(-2:ℂ)*x 22+(-1:ℂ)*x 27+(-4:ℂ)*x 84+(-2:ℂ)*x 95=0
  T316 : (1:ℂ)*x 21+(-1:ℂ)*x 22+(-1:ℂ)*x 46+(-1:ℂ)*x 51+(-4:ℂ)*x 72+(-1:ℂ)*x 83+(-1:ℂ)*x 95=0
  T324 : (-1:ℂ)*x 6+(-1:ℂ)*x 11+(1:ℂ)*x 21+(-1:ℂ)*x 22+(-1:ℂ)*x 71+(-4:ℂ)*x 92+(-1:ℂ)*x 95=0
  T332 : (1:ℂ)*x 21+(-1:ℂ)*x 22+(-1:ℂ)*x 30+(-1:ℂ)*x 35+(-4:ℂ)*x 80+(-1:ℂ)*x 91+(-1:ℂ)*x 95=0
  T50 : (4:ℂ)*x 0+(1:ℂ)*x 13+(1:ℂ)*x 26+(1:ℂ)*x 38+(1:ℂ)*x 51+(2:ℂ)*x 63+(1:ℂ)*x 65+(1:ℂ)*x 95=0
  T52 : (-2:ℂ)*x 2+(1:ℂ)*x 13+(-1:ℂ)*x 21+(1:ℂ)*x 26+(1:ℂ)*x 38+(-1:ℂ)*x 43+(1:ℂ)*x 51+(1:ℂ)*x 65+(-1:ℂ)*x 69+(-1:ℂ)*x 73+(-1:ℂ)*x 87+(-1:ℂ)*x 91+(-1:ℂ)*x 95=0
  origin : (-2:ℂ)*s+(1:ℂ)*x 0=0

set_option maxHeartbeats 12000000 in
theorem complex_symbol_unique {s:ℂ} {x:ℕ→ℂ} (h:ComplexRelations s x) (i:ℕ) (fit:i<96):x i=(manin[i]!:ℂ)*s:=by
  have e0:(1:ℂ)*x 63=0:=by linear_combination h.R0-(1:ℂ)*h.S0
  have e1:(4:ℂ)*x 0+(1:ℂ)*x 21+(1:ℂ)*x 43=0:=by linear_combination h.T30-(1:ℂ)*e0
  have e2:(1:ℂ)*x 21+(-1:ℂ)*x 26+(1:ℂ)*x 43+(-2:ℂ)*x 66+(-1:ℂ)*x 82+(-1:ℂ)*x 90+(-1:ℂ)*x 95=0:=by linear_combination h.T34-(-1:ℂ)*e0
  have e3:(4:ℂ)*x 0+(1:ℂ)*x 13+(1:ℂ)*x 26+(1:ℂ)*x 38+(1:ℂ)*x 51+(1:ℂ)*x 65+(1:ℂ)*x 95=0:=by linear_combination h.T50-(2:ℂ)*e0
  have e4:(1:ℂ)*x 10+(-1:ℂ)*x 11+(1:ℂ)*x 81=0:=by linear_combination h.R10-(1:ℂ)*h.S11
  have e5:(1:ℂ)*x 17+(1:ℂ)*x 87+(-1:ℂ)*x 89=0:=by linear_combination h.R14-(1:ℂ)*h.S14
  have e6:(1:ℂ)*x 15=0:=by linear_combination h.R15-(1:ℂ)*h.S16
  have e7:(1:ℂ)*x 17=0:=by linear_combination h.S15-(1:ℂ)*e6
  have e8:(-1:ℂ)*x 49=0:=by linear_combination h.plus15-(1:ℂ)*e6
  have e9:(1:ℂ)*x 46+(1:ℂ)*x 71=0:=by linear_combination h.R46-(-1:ℂ)*e8
  have e10:(-1:ℂ)*x 47=0:=by linear_combination h.plus17-(1:ℂ)*e7
  have e11:(1:ℂ)*x 87+(-1:ℂ)*x 89=0:=by linear_combination e5-(1:ℂ)*e7
  have e12:(1:ℂ)*x 48+(1:ℂ)*x 72=0:=by linear_combination h.R47-(-1:ℂ)*e10
  have e13:(1:ℂ)*x 13+(1:ℂ)*x 58+(1:ℂ)*x 87=0:=by linear_combination h.R13-(-1:ℂ)*e11
  have e14:(1:ℂ)*x 18+(1:ℂ)*x 71=0:=by linear_combination h.plus18-(-1:ℂ)*e9
  have e15:(-1:ℂ)*x 6+(-1:ℂ)*x 11+(1:ℂ)*x 18+(1:ℂ)*x 21+(-1:ℂ)*x 22+(-4:ℂ)*x 92+(-1:ℂ)*x 95=0:=by linear_combination h.T324-(-1:ℂ)*e14
  have e16:(-1:ℂ)*x 37+(-1:ℂ)*x 45=0:=by linear_combination h.plus19-(1:ℂ)*h.S19
  have e17:(1:ℂ)*x 18+(-1:ℂ)*x 45+(1:ℂ)*x 77=0:=by linear_combination h.R18-(-1:ℂ)*e16
  have e18:(1:ℂ)*x 2+(1:ℂ)*x 21+(-1:ℂ)*x 22=0:=by linear_combination h.R2-(1:ℂ)*h.S22
  have e19:(1:ℂ)*x 24+(-1:ℂ)*x 25+(1:ℂ)*x 84=0:=by linear_combination h.R23-(1:ℂ)*h.S23
  have e20:(-1:ℂ)*x 25=0:=by linear_combination e19-(1:ℂ)*h.S24
  have e21:(1:ℂ)*x 22+(1:ℂ)*x 83=0:=by linear_combination h.R22-(-1:ℂ)*e20
  have e22:(-1:ℂ)*x 22+(1:ℂ)*x 26=0:=by linear_combination h.S26-(1:ℂ)*e21
  have e23:(1:ℂ)*x 44+(-1:ℂ)*x 45+(1:ℂ)*x 82=0:=by linear_combination h.R27-(1:ℂ)*h.S27
  have e24:(1:ℂ)*x 11+(-1:ℂ)*x 82+(1:ℂ)*x 90=0:=by linear_combination h.R11-(1:ℂ)*h.S28
  have e25:(-1:ℂ)*x 34+(-1:ℂ)*x 81=0:=by linear_combination h.plus30-(1:ℂ)*h.S30
  have e26:(1:ℂ)*x 53+(1:ℂ)*x 69+(-1:ℂ)*x 81=0:=by linear_combination h.R34-(-1:ℂ)*e25
  have e27:(-2:ℂ)*x 33=0:=by linear_combination h.plus31-(1:ℂ)*h.S31
  have e28:(1:ℂ)*x 18+(-1:ℂ)*x 38+(-1:ℂ)*x 45=0:=by linear_combination e17-(1:ℂ)*h.S38
  have e29:(1:ℂ)*x 51+(1:ℂ)*x 70+(-1:ℂ)*x 94=0:=by linear_combination h.R4-(1:ℂ)*h.S4
  have e30:(-1:ℂ)*x 51+(-1:ℂ)*x 59=0:=by linear_combination h.plus5-(1:ℂ)*h.S5
  have e31:(1:ℂ)*x 12+(1:ℂ)*x 70=0:=by linear_combination h.plus12-(-1:ℂ)*h.S52
  have e32:(-1:ℂ)*x 12+(1:ℂ)*x 51+(-1:ℂ)*x 94=0:=by linear_combination e29-(1:ℂ)*e31
  have e33:(1:ℂ)*x 6+(1:ℂ)*x 21+(1:ℂ)*x 43+(-1:ℂ)*x 67+(-2:ℂ)*x 95=0:=by linear_combination h.T32-(-1:ℂ)*h.S6
  have e34:(1:ℂ)*x 6+(-1:ℂ)*x 7+(1:ℂ)*x 91=0:=by linear_combination h.R6-(1:ℂ)*h.S7
  have e35:(1:ℂ)*x 7=0:=by linear_combination h.R7-(1:ℂ)*h.S8
  have e36:(-1:ℂ)*x 57=0:=by linear_combination h.plus7-(1:ℂ)*e35
  have e37:(1:ℂ)*x 6+(1:ℂ)*x 91=0:=by linear_combination e34-(-1:ℂ)*e35
  have e38:(1:ℂ)*x 54+(1:ℂ)*x 67=0:=by linear_combination h.R54-(-1:ℂ)*e36
  have e39:(1:ℂ)*x 10+(1:ℂ)*x 67=0:=by linear_combination h.plus10-(-1:ℂ)*e38
  have e40:(1:ℂ)*x 6+(1:ℂ)*x 10+(1:ℂ)*x 21+(1:ℂ)*x 43+(-2:ℂ)*x 95=0:=by linear_combination e33-(-1:ℂ)*e39
  have e41:(-1:ℂ)*x 38+(-1:ℂ)*x 45+(-1:ℂ)*x 87=0:=by linear_combination e28-(1:ℂ)*h.S18
  have e42:(1:ℂ)*x 11+(1:ℂ)*x 69+(-1:ℂ)*x 81=0:=by linear_combination e26-(-1:ℂ)*h.plus11
  have e43:(1:ℂ)*x 3+(1:ℂ)*x 44+(1:ℂ)*x 94=0:=by linear_combination h.R3-(1:ℂ)*h.plus20
  have e44:(1:ℂ)*x 22+(1:ℂ)*x 61+(1:ℂ)*x 65=0:=by linear_combination h.R42-(-1:ℂ)*h.plus22
  have e45:(1:ℂ)*x 3+(1:ℂ)*x 22+(1:ℂ)*x 65=0:=by linear_combination e44-(-1:ℂ)*h.plus3
  have e46:(1:ℂ)*x 6+(1:ℂ)*x 13+(1:ℂ)*x 87=0:=by linear_combination e13-(-1:ℂ)*h.plus6
  have e47:(1:ℂ)*x 2+(1:ℂ)*x 21+(-1:ℂ)*x 26=0:=by linear_combination e18-(1:ℂ)*e22
  have e48:(1:ℂ)*x 3+(1:ℂ)*x 26+(1:ℂ)*x 65=0:=by linear_combination e45-(-1:ℂ)*e22
  have e49:(1:ℂ)*x 12+(-1:ℂ)*x 51+(1:ℂ)*x 66=0:=by linear_combination h.R12-(-1:ℂ)*e30
  have e50:(1:ℂ)*x 13+(-1:ℂ)*x 51=0:=by linear_combination h.S13-(-1:ℂ)*e30
  have e51:(1:ℂ)*x 10+(1:ℂ)*x 21+(1:ℂ)*x 43+(-1:ℂ)*x 91+(-2:ℂ)*x 95=0:=by linear_combination e40-(1:ℂ)*e37
  have e52:(1:ℂ)*x 13+(1:ℂ)*x 87+(-1:ℂ)*x 91=0:=by linear_combination e46-(1:ℂ)*e37
  have e53:(-1:ℂ)*x 11+(1:ℂ)*x 81+(-1:ℂ)*x 91=0:=by linear_combination e4-(1:ℂ)*h.S10
  have e54:(1:ℂ)*x 21+(1:ℂ)*x 43+(-2:ℂ)*x 91+(-2:ℂ)*x 95=0:=by linear_combination e51-(1:ℂ)*h.S10
  have e55:(1:ℂ)*x 51+(1:ℂ)*x 90+(-1:ℂ)*x 94=0:=by linear_combination e32-(-1:ℂ)*h.S12
  have e56:(-1:ℂ)*x 51+(1:ℂ)*x 66+(-1:ℂ)*x 90=0:=by linear_combination e49-(1:ℂ)*h.S12
  have e57:(1:ℂ)*x 13+(-1:ℂ)*x 21+(1:ℂ)*x 26+(1:ℂ)*x 38+(-1:ℂ)*x 43+(1:ℂ)*x 51+(1:ℂ)*x 65+(-1:ℂ)*x 69+(-1:ℂ)*x 73+(-1:ℂ)*x 87+(-1:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination h.T52-(-2:ℂ)*h.S2
  have e58:(1:ℂ)*x 21+(-1:ℂ)*x 26+(-1:ℂ)*x 95=0:=by linear_combination e47-(1:ℂ)*h.S2
  have e59:(-1:ℂ)*x 21+(1:ℂ)*x 44+(1:ℂ)*x 94=0:=by linear_combination e43-(1:ℂ)*h.S3
  have e60:(-1:ℂ)*x 21+(1:ℂ)*x 26+(1:ℂ)*x 65=0:=by linear_combination e48-(1:ℂ)*h.S3
  have e61:(8:ℂ)*s+(1:ℂ)*x 21+(1:ℂ)*x 43=0:=by linear_combination e1-(4:ℂ)*h.origin
  have e62:(8:ℂ)*s+(1:ℂ)*x 13+(1:ℂ)*x 26+(1:ℂ)*x 38+(1:ℂ)*x 51+(1:ℂ)*x 65+(1:ℂ)*x 95=0:=by linear_combination e3-(4:ℂ)*h.origin
  have e63:(-1:ℂ)*x 21+(1:ℂ)*x 45+(-1:ℂ)*x 82+(1:ℂ)*x 94=0:=by linear_combination e59-(1:ℂ)*e23
  have e64:(1:ℂ)*x 11+(1:ℂ)*x 13+(-1:ℂ)*x 21+(1:ℂ)*x 26+(1:ℂ)*x 38+(-1:ℂ)*x 43+(1:ℂ)*x 51+(1:ℂ)*x 65+(-1:ℂ)*x 73+(-1:ℂ)*x 81+(-1:ℂ)*x 87+(-1:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination e57-(-1:ℂ)*e42
  have e65:(1:ℂ)*x 13+(-1:ℂ)*x 21+(1:ℂ)*x 26+(1:ℂ)*x 38+(-1:ℂ)*x 43+(1:ℂ)*x 51+(1:ℂ)*x 65+(-1:ℂ)*x 73+(-1:ℂ)*x 87+(-2:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination e64-(-1:ℂ)*e53
  have e66:(-1:ℂ)*x 21+(1:ℂ)*x 45+(1:ℂ)*x 51+(-1:ℂ)*x 82+(1:ℂ)*x 90=0:=by linear_combination e63-(-1:ℂ)*e55
  have e67:(1:ℂ)*x 21+(-1:ℂ)*x 26+(1:ℂ)*x 43+(-2:ℂ)*x 51+(-1:ℂ)*x 82+(-3:ℂ)*x 90+(-1:ℂ)*x 95=0:=by linear_combination e2-(-2:ℂ)*e56
  have e68:(1:ℂ)*x 13+(-1:ℂ)*x 21+(2:ℂ)*x 26+(1:ℂ)*x 38+(-1:ℂ)*x 43+(1:ℂ)*x 45+(1:ℂ)*x 51+(1:ℂ)*x 65+(-1:ℂ)*x 87+(-2:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination e65-(-1:ℂ)*h.R26
  have e69:(1:ℂ)*x 51+(1:ℂ)*x 87+(-1:ℂ)*x 91=0:=by linear_combination e52-(1:ℂ)*e50
  have e70:(8:ℂ)*s+(1:ℂ)*x 26+(1:ℂ)*x 38+(2:ℂ)*x 51+(1:ℂ)*x 65+(1:ℂ)*x 95=0:=by linear_combination e62-(1:ℂ)*e50
  have e71:(-1:ℂ)*x 21+(2:ℂ)*x 26+(1:ℂ)*x 38+(-1:ℂ)*x 43+(1:ℂ)*x 45+(2:ℂ)*x 51+(1:ℂ)*x 65+(-1:ℂ)*x 87+(-2:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination e68-(1:ℂ)*e50
  have e72:(-1:ℂ)*x 26+(-1:ℂ)*x 45+(-1:ℂ)*x 87=0:=by linear_combination e41-(1:ℂ)*h.plus26
  have e73:(8:ℂ)*s+(2:ℂ)*x 26+(2:ℂ)*x 51+(1:ℂ)*x 65+(1:ℂ)*x 95=0:=by linear_combination e70-(-1:ℂ)*h.plus26
  have e74:(-1:ℂ)*x 21+(3:ℂ)*x 26+(-1:ℂ)*x 43+(1:ℂ)*x 45+(2:ℂ)*x 51+(1:ℂ)*x 65+(-1:ℂ)*x 87+(-2:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination e71-(-1:ℂ)*h.plus26
  have e75:(2:ℂ)*x 21+(-2:ℂ)*x 91+(-2:ℂ)*x 95=0:=by linear_combination e54-(-1:ℂ)*h.plus21
  have e76:(8:ℂ)*s+(2:ℂ)*x 21=0:=by linear_combination e61-(-1:ℂ)*h.plus21
  have e77:(2:ℂ)*x 21+(-1:ℂ)*x 26+(-2:ℂ)*x 51+(-1:ℂ)*x 82+(-3:ℂ)*x 90+(-1:ℂ)*x 95=0:=by linear_combination e67-(-1:ℂ)*h.plus21
  have e78:(-2:ℂ)*x 21+(3:ℂ)*x 26+(1:ℂ)*x 45+(2:ℂ)*x 51+(1:ℂ)*x 65+(-1:ℂ)*x 87+(-2:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination e74-(1:ℂ)*h.plus21
  have e79:(8:ℂ)*s+(1:ℂ)*x 21+(1:ℂ)*x 26+(2:ℂ)*x 51+(1:ℂ)*x 95=0:=by linear_combination e73-(1:ℂ)*e60
  have e80:(-1:ℂ)*x 21+(2:ℂ)*x 26+(1:ℂ)*x 45+(2:ℂ)*x 51+(-1:ℂ)*x 87+(-2:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination e78-(1:ℂ)*e60
  have e81:(-1:ℂ)*x 26+(-1:ℂ)*x 45+(1:ℂ)*x 51+(-1:ℂ)*x 91=0:=by linear_combination e72-(-1:ℂ)*e69
  have e82:(-1:ℂ)*x 21+(2:ℂ)*x 26+(1:ℂ)*x 45+(3:ℂ)*x 51+(-3:ℂ)*x 91+(1:ℂ)*x 95=0:=by linear_combination e80-(-1:ℂ)*e69
  have e83:(-1:ℂ)*x 21+(-1:ℂ)*x 26+(-1:ℂ)*x 45+(1:ℂ)*x 51+(1:ℂ)*x 95=0:=by linear_combination e81-((1:ℂ)/2)*e75
  have e84:(-4:ℂ)*x 21+(2:ℂ)*x 26+(1:ℂ)*x 45+(3:ℂ)*x 51+(4:ℂ)*x 95=0:=by linear_combination e82-((3:ℂ)/2)*e75
  have e85:(3:ℂ)*x 21+(-1:ℂ)*x 26+(-1:ℂ)*x 45+(-3:ℂ)*x 51+(-4:ℂ)*x 90+(-1:ℂ)*x 95=0:=by linear_combination e77-(1:ℂ)*e66
  have e86:(-4:ℂ)*s+(-1:ℂ)*x 26+(-1:ℂ)*x 95=0:=by linear_combination e58-((1:ℂ)/2)*e76
  have e87:(4:ℂ)*s+(1:ℂ)*x 26+(2:ℂ)*x 51+(1:ℂ)*x 95=0:=by linear_combination e79-((1:ℂ)/2)*e76
  have e88:(4:ℂ)*s+(-1:ℂ)*x 26+(-1:ℂ)*x 45+(1:ℂ)*x 51+(1:ℂ)*x 95=0:=by linear_combination e83-((-1:ℂ)/2)*e76
  have e89:(16:ℂ)*s+(2:ℂ)*x 26+(1:ℂ)*x 45+(3:ℂ)*x 51+(4:ℂ)*x 95=0:=by linear_combination e84-(-2:ℂ)*e76
  have e90:(20:ℂ)*s+(1:ℂ)*x 26+(4:ℂ)*x 51+(5:ℂ)*x 95=0:=by linear_combination e89-(-1:ℂ)*e88
  have e91:(12:ℂ)*s+(-1:ℂ)*x 26+(3:ℂ)*x 95=0:=by linear_combination e90-(2:ℂ)*e87
  have e92:(16:ℂ)*s+(4:ℂ)*x 95=0:=by linear_combination e91-(1:ℂ)*e86
  have z95:x 95=(-4:ℂ)*s:=by linear_combination ((1:ℂ)/4)*e92
  have z26:x 26=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e86-(1:ℂ)*z95
  have z51:x 51=(0:ℂ)*s:=by linear_combination ((1:ℂ)/2)*e87-((1:ℂ)/2)*z95-((1:ℂ)/2)*z26
  have z45:x 45=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e88-(1:ℂ)*z26-(-1:ℂ)*z51-(-1:ℂ)*z95
  have z21:x 21=(-4:ℂ)*s:=by linear_combination ((1:ℂ)/2)*e76
  have z90:x 90=(-2:ℂ)*s:=by linear_combination ((-1:ℂ)/4)*e85-((-3:ℂ)/4)*z21-((1:ℂ)/4)*z95-((1:ℂ)/4)*z26-((3:ℂ)/4)*z51-((1:ℂ)/4)*z45
  have z82:x 82=(2:ℂ)*s:=by linear_combination (-1:ℂ)*e66-(1:ℂ)*z21-(-1:ℂ)*z45-(-1:ℂ)*z51-(-1:ℂ)*z90
  have z91:x 91=(0:ℂ)*s:=by linear_combination ((-1:ℂ)/2)*e75-(-1:ℂ)*z21-(1:ℂ)*z95
  have z87:x 87=(0:ℂ)*s:=by linear_combination (1:ℂ)*e69-(-1:ℂ)*z91-(1:ℂ)*z51
  have z65:x 65=(-4:ℂ)*s:=by linear_combination (1:ℂ)*e60-(1:ℂ)*z26-(-1:ℂ)*z21
  have z43:x 43=(-4:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus21-(-1:ℂ)*z21
  have z38:x 38=(0:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus26-(-1:ℂ)*z26
  have z13:x 13=(0:ℂ)*s:=by linear_combination (1:ℂ)*e50-(-1:ℂ)*z51
  have z73:x 73=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.R26-(1:ℂ)*z26-(1:ℂ)*z45
  have z66:x 66=(-2:ℂ)*s:=by linear_combination (1:ℂ)*e56-(-1:ℂ)*z51-(-1:ℂ)*z90
  have z94:x 94=(-2:ℂ)*s:=by linear_combination (-1:ℂ)*e55-(-1:ℂ)*z51-(-1:ℂ)*z90
  have z11:x 11=(4:ℂ)*s:=by linear_combination (1:ℂ)*e24-(1:ℂ)*z90-(-1:ℂ)*z82
  have z81:x 81=(4:ℂ)*s:=by linear_combination (1:ℂ)*e53-(-1:ℂ)*z11-(-1:ℂ)*z91
  have z69:x 69=(0:ℂ)*s:=by linear_combination (1:ℂ)*e42-(-1:ℂ)*z81-(1:ℂ)*z11
  have z44:x 44=(-2:ℂ)*s:=by linear_combination (1:ℂ)*e23-(1:ℂ)*z82-(-1:ℂ)*z45
  have z0:x 0=(2:ℂ)*s:=by linear_combination (1:ℂ)*h.origin
  have z3:x 3=(4:ℂ)*s:=by linear_combination (1:ℂ)*h.S3-(1:ℂ)*z21
  have z2:x 2=(4:ℂ)*s:=by linear_combination (1:ℂ)*h.S2-(1:ℂ)*z95
  have z12:x 12=(2:ℂ)*s:=by linear_combination (1:ℂ)*h.S12-(1:ℂ)*z90
  have z10:x 10=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S10-(1:ℂ)*z91
  have z6:x 6=(0:ℂ)*s:=by linear_combination (1:ℂ)*e37-(1:ℂ)*z91
  have z59:x 59=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e30-(1:ℂ)*z51
  have z22:x 22=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e22-(-1:ℂ)*z26
  have z58:x 58=(0:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus6-(-1:ℂ)*z6
  have z61:x 61=(4:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus3-(-1:ℂ)*z3
  have z42:x 42=(0:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus22-(-1:ℂ)*z22
  have z20:x 20=(-2:ℂ)*s:=by linear_combination (1:ℂ)*h.plus20-(-1:ℂ)*z44
  have z53:x 53=(4:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus11-(-1:ℂ)*z11
  have z18:x 18=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S18-(1:ℂ)*z87
  have z67:x 67=(0:ℂ)*s:=by linear_combination (1:ℂ)*e39-(1:ℂ)*z10
  have z54:x 54=(0:ℂ)*s:=by linear_combination (1:ℂ)*e38-(1:ℂ)*z67
  have z92:x 92=(-1:ℂ)*s:=by linear_combination ((-1:ℂ)/4)*e15-((-1:ℂ)/4)*z21-((1:ℂ)/4)*z95-((1:ℂ)/4)*z22-((1:ℂ)/4)*z11-((1:ℂ)/4)*z6-((-1:ℂ)/4)*z18
  have z57:x 57=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e36
  have z7:x 7=(0:ℂ)*s:=by linear_combination (1:ℂ)*e35
  have z8:x 8=(1:ℂ)*s:=by linear_combination (1:ℂ)*h.S8-(1:ℂ)*z92
  have z9:x 9=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S7-(1:ℂ)*z7
  have z93:x 93=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S6-(1:ℂ)*z6
  have z70:x 70=(-2:ℂ)*s:=by linear_combination (1:ℂ)*e31-(1:ℂ)*z12
  have z52:x 52=(2:ℂ)*s:=by linear_combination (1:ℂ)*h.S52-(1:ℂ)*z70
  have z5:x 5=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S5-(1:ℂ)*z51
  have z4:x 4=(2:ℂ)*s:=by linear_combination (1:ℂ)*h.S4-(1:ℂ)*z94
  have z77:x 77=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S38-(1:ℂ)*z38
  have z33:x 33=(0:ℂ)*s:=by linear_combination ((-1:ℂ)/2)*e27
  have z31:x 31=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S31-(1:ℂ)*z33
  have z34:x 34=(-4:ℂ)*s:=by linear_combination (-1:ℂ)*e25-(1:ℂ)*z81
  have z30:x 30=(-4:ℂ)*s:=by linear_combination (1:ℂ)*h.S30-(1:ℂ)*z81
  have z28:x 28=(-2:ℂ)*s:=by linear_combination (1:ℂ)*h.S28-(1:ℂ)*z82
  have z27:x 27=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S27-(1:ℂ)*z45
  have z83:x 83=(0:ℂ)*s:=by linear_combination (1:ℂ)*e21-(1:ℂ)*z22
  have z84:x 84=(1:ℂ)*s:=by linear_combination ((-1:ℂ)/4)*h.T38-((-1:ℂ)/4)*z21-((1:ℂ)/2)*z95-((1:ℂ)/2)*z22-((1:ℂ)/4)*z27
  have z25:x 25=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e20
  have z24:x 24=(-1:ℂ)*s:=by linear_combination (1:ℂ)*h.S24-(1:ℂ)*z84
  have z23:x 23=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S23-(1:ℂ)*z25
  have z85:x 85=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S22-(1:ℂ)*z22
  have z37:x 37=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e16-(1:ℂ)*z45
  have z19:x 19=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S19-(1:ℂ)*z37
  have z71:x 71=(0:ℂ)*s:=by linear_combination (1:ℂ)*e14-(1:ℂ)*z18
  have z46:x 46=(0:ℂ)*s:=by linear_combination (1:ℂ)*e9-(1:ℂ)*z71
  have z89:x 89=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e11-(-1:ℂ)*z87
  have z72:x 72=(0:ℂ)*s:=by linear_combination ((-1:ℂ)/4)*h.T316-((-1:ℂ)/4)*z21-((1:ℂ)/4)*z95-((1:ℂ)/4)*z22-((1:ℂ)/4)*z83-((1:ℂ)/4)*z46-((1:ℂ)/4)*z51
  have z48:x 48=(0:ℂ)*s:=by linear_combination (1:ℂ)*e12-(1:ℂ)*z72
  have z16:x 16=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.plus16-(-1:ℂ)*z48
  have z47:x 47=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e10
  have z17:x 17=(0:ℂ)*s:=by linear_combination (1:ℂ)*e7
  have z49:x 49=(0:ℂ)*s:=by linear_combination (-1:ℂ)*e8
  have z15:x 15=(0:ℂ)*s:=by linear_combination (1:ℂ)*e6
  have z88:x 88=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S16-(1:ℂ)*z16
  have z14:x 14=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S14-(1:ℂ)*z89
  have z29:x 29=(-4:ℂ)*s:=by linear_combination (1:ℂ)*h.S11-(1:ℂ)*z11
  have z63:x 63=(0:ℂ)*s:=by linear_combination (1:ℂ)*e0
  have z64:x 64=(-2:ℂ)*s:=by linear_combination (1:ℂ)*h.S0-(1:ℂ)*z0
  have z35:x 35=(-4:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus29-(-1:ℂ)*z29
  have z80:x 80=(2:ℂ)*s:=by linear_combination ((-1:ℂ)/4)*h.T332-((-1:ℂ)/4)*z21-((1:ℂ)/4)*z95-((1:ℂ)/4)*z22-((1:ℂ)/4)*z35-((1:ℂ)/4)*z91-((1:ℂ)/4)*z30
  have z55:x 55=(0:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus9-(-1:ℂ)*z9
  have z56:x 56=(1:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus8-(-1:ℂ)*z8
  have z68:x 68=(-1:ℂ)*s:=by linear_combination (1:ℂ)*h.R55-(1:ℂ)*z55-(1:ℂ)*z56
  have z50:x 50=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.R5-(1:ℂ)*z5-(1:ℂ)*z93
  have z60:x 60=(2:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus4-(-1:ℂ)*z4
  have z74:x 74=(2:ℂ)*s:=by linear_combination (1:ℂ)*h.R43-(1:ℂ)*z43-(1:ℂ)*z60
  have z39:x 39=(0:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus25-(-1:ℂ)*z25
  have z40:x 40=(-1:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus24-(-1:ℂ)*z24
  have z76:x 76=(1:ℂ)*s:=by linear_combination (1:ℂ)*h.R39-(1:ℂ)*z39-(1:ℂ)*z40
  have z41:x 41=(0:ℂ)*s:=by linear_combination (-1:ℂ)*h.plus23-(-1:ℂ)*z23
  have z75:x 75=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.R38-(1:ℂ)*z38-(1:ℂ)*z41
  have z78:x 78=(2:ℂ)*s:=by linear_combination (1:ℂ)*h.R35-(1:ℂ)*z35-(1:ℂ)*z52
  have z32:x 32=(-2:ℂ)*s:=by linear_combination (1:ℂ)*h.R31-(1:ℂ)*z31-(1:ℂ)*z80
  have z79:x 79=(4:ℂ)*s:=by linear_combination (1:ℂ)*h.R30-(1:ℂ)*z30-(1:ℂ)*z33
  have z86:x 86=(2:ℂ)*s:=by linear_combination (1:ℂ)*h.S20-(1:ℂ)*z20
  have z36:x 36=(-2:ℂ)*s:=by linear_combination (1:ℂ)*h.R19-(1:ℂ)*z19-(1:ℂ)*z86
  have z1:x 1=(0:ℂ)*s:=by linear_combination (1:ℂ)*h.S1-(1:ℂ)*z63
  have z62:x 62=(4:ℂ)*s:=by linear_combination (1:ℂ)*h.R1-(1:ℂ)*z1-(1:ℂ)*z95
  interval_cases i
  · have v:manin[0]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z0
  · have v:manin[1]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z1
  · have v:manin[2]! = (4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z2
  · have v:manin[3]! = (4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z3
  · have v:manin[4]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z4
  · have v:manin[5]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z5
  · have v:manin[6]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z6
  · have v:manin[7]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z7
  · have v:manin[8]! = (1:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z8
  · have v:manin[9]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z9
  · have v:manin[10]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z10
  · have v:manin[11]! = (4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z11
  · have v:manin[12]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z12
  · have v:manin[13]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z13
  · have v:manin[14]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z14
  · have v:manin[15]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z15
  · have v:manin[16]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z16
  · have v:manin[17]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z17
  · have v:manin[18]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z18
  · have v:manin[19]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z19
  · have v:manin[20]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z20
  · have v:manin[21]! = (-4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z21
  · have v:manin[22]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z22
  · have v:manin[23]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z23
  · have v:manin[24]! = (-1:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z24
  · have v:manin[25]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z25
  · have v:manin[26]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z26
  · have v:manin[27]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z27
  · have v:manin[28]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z28
  · have v:manin[29]! = (-4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z29
  · have v:manin[30]! = (-4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z30
  · have v:manin[31]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z31
  · have v:manin[32]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z32
  · have v:manin[33]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z33
  · have v:manin[34]! = (-4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z34
  · have v:manin[35]! = (-4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z35
  · have v:manin[36]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z36
  · have v:manin[37]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z37
  · have v:manin[38]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z38
  · have v:manin[39]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z39
  · have v:manin[40]! = (-1:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z40
  · have v:manin[41]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z41
  · have v:manin[42]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z42
  · have v:manin[43]! = (-4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z43
  · have v:manin[44]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z44
  · have v:manin[45]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z45
  · have v:manin[46]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z46
  · have v:manin[47]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z47
  · have v:manin[48]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z48
  · have v:manin[49]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z49
  · have v:manin[50]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z50
  · have v:manin[51]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z51
  · have v:manin[52]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z52
  · have v:manin[53]! = (4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z53
  · have v:manin[54]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z54
  · have v:manin[55]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z55
  · have v:manin[56]! = (1:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z56
  · have v:manin[57]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z57
  · have v:manin[58]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z58
  · have v:manin[59]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z59
  · have v:manin[60]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z60
  · have v:manin[61]! = (4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z61
  · have v:manin[62]! = (4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z62
  · have v:manin[63]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z63
  · have v:manin[64]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z64
  · have v:manin[65]! = (-4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z65
  · have v:manin[66]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z66
  · have v:manin[67]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z67
  · have v:manin[68]! = (-1:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z68
  · have v:manin[69]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z69
  · have v:manin[70]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z70
  · have v:manin[71]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z71
  · have v:manin[72]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z72
  · have v:manin[73]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z73
  · have v:manin[74]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z74
  · have v:manin[75]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z75
  · have v:manin[76]! = (1:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z76
  · have v:manin[77]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z77
  · have v:manin[78]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z78
  · have v:manin[79]! = (4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z79
  · have v:manin[80]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z80
  · have v:manin[81]! = (4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z81
  · have v:manin[82]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z82
  · have v:manin[83]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z83
  · have v:manin[84]! = (1:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z84
  · have v:manin[85]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z85
  · have v:manin[86]! = (2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z86
  · have v:manin[87]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z87
  · have v:manin[88]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z88
  · have v:manin[89]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z89
  · have v:manin[90]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z90
  · have v:manin[91]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z91
  · have v:manin[92]! = (-1:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z92
  · have v:manin[93]! = (0:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z93
  · have v:manin[94]! = (-2:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z94
  · have v:manin[95]! = (-4:ℤ):=by decide
    rw [v]; simpa only [Int.cast_ofNat,Int.cast_zero,Int.cast_one,Int.cast_neg] using z95
set_option maxHeartbeats 2500000 in
theorem complex_table_satisfies (s:ℂ):ComplexRelations s (fun i=>(manin[i]!:ℂ)*s):=by
  constructor <;> norm_num [manin] <;> ring
#print axioms complex_symbol_unique
#print axioms complex_table_satisfies
end PowerfulEuclid.TwistSymbols
