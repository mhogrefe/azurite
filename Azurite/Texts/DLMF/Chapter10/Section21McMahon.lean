/-
Copyright © 2026 Mikhail Hogrefe

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Texts.DLMF.Chapter10.Section21McMahonRev
public import Azurite.Texts.DLMF.Chapter10.Section21Sigma

@[expose] public section

/-!
# DLMF 10.21.19, 10.21.20: McMahon's expansions for large zeros

`ρ_ν(t) = θ_ν⁻¹(πt − π/2)` and 10.18.18 `θ_ν(x) = x − (ν/2 + 1/4)π + ∑_{k<4} t_k/x^{2k+1} + O(x^{−9})`
give `F(ρ) = a + O(ρ^{−9})`, `a = (t + ν/2 − 1/4)π`; reverting (`mcmahon_rev`) yields
**10.21.19** with DLMF's printed coefficients (`dlmf_10_21_19_rho`, and for `j_{ν,m}`, `y_{ν,m}` in
`dlmf_10_21_19`), error `O(a^{−9})`. Likewise `σ_ν` from 10.18.21 with `b = (t + ν/2 + 1/4)π`
(**10.21.20**; the fourth `φ_ν` coefficient `besselPhiCoeff_three` is computed here, DLMF prints
three). The reversion identity `S(F(1/r)) − 1/r = r⁹N(r) + ⋯` was found by exact rational
arithmetic and is checked by `ring` (`mcmP_theta`, `mcmP_phi`). All eight printed McMahon
coefficients agree with the reversion (no errata). 10.21.21 (zeros of `J″_ν`) is not treated.
-/

open Filter Topology Set
open scoped Real

namespace Azurite.DLMF

/-! ### The fourth coefficient of 10.18.21 -/

theorem besselPhiCoeff_three (ν : ℝ) :
    besselPhiCoeff ν 3 = (5 * (4 * ν ^ 2) ^ 4 + 2380 * (4 * ν ^ 2) ^ 3 - 88354 * (4 * ν ^ 2) ^ 2 +
      629196 * (4 * ν ^ 2) - 543483) / 229376 := by
  set μ := 4 * ν ^ 2
  set b := besselPhiA ν
  set r := recipCoeffR b
  have hb0 : b 0 = 1 := besselPhiA_zero ν
  have hr0 : r 0 = 1 := recipCoeffR_zero hb0
  have hb1 : b 1 = (3 - μ) / 8 := by
    simp [b, besselPhiA, besselN2CoeffR, besselM2CoeffR, μ]; ring
  have hb2 : b 2 = (-μ ^ 2 + 46 * μ - 45) / 128 := by
    simp [b, besselPhiA, besselN2CoeffR, besselM2CoeffR, Finset.prod_range_succ, μ]; ring
  have hb3 : b 3 = (-μ ^ 3 + 185 * μ ^ 2 - 1759 * μ + 1575) / 1024 := by
    simp [b, besselPhiA, besselN2CoeffR, besselM2CoeffR, Finset.prod_range_succ, μ]; ring
  have hb4 : b 4 = (-5 * μ ^ 4 + 2380 * μ ^ 3 - 78470 * μ ^ 2 + 572220 * μ - 496125) / 32768 := by
    simp [b, besselPhiA, besselN2CoeffR, besselM2CoeffR, Finset.prod_range_succ, μ]; ring
  have conv : ∀ s, 0 < s → ∑ k ∈ Finset.range (s + 1), b k * r (s - k) = 0 := fun s hs => by
    have := recipCoeffR_conv hb0 s
    rwa [if_neg (by omega)] at this
  have e1 := conv 1 one_pos
  have e2 := conv 2 two_pos
  have e3 := conv 3 (by norm_num)
  have e4 := conv 4 (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    Nat.sub_zero] at e1 e2 e3 e4
  norm_num at e1 e2 e3 e4
  rw [hb0, hr0, hb1] at e1
  have hr1 : r 1 = (μ - 3) / 8 := by linear_combination e1
  rw [hb0, hr0, hb1, hb2, hr1] at e2
  have hr2 : r 2 = (3 * μ ^ 2 - 58 * μ + 63) / 128 := by linear_combination e2
  rw [hb0, hr0, hb1, hb2, hb3, hr1, hr2] at e3
  have hr3 : r 3 = (5 * μ ^ 3 - 301 * μ ^ 2 + 2179 * μ - 1899) / 1024 := by
    linear_combination e3
  rw [hb0, hr0, hb1, hb2, hb3, hb4, hr1, hr2, hr3] at e4
  have hr4 : r 4 = (35 * μ ^ 4 - 4788 * μ ^ 3 + 105786 * μ ^ 2 - 644388 * μ + 543483) / 32768 := by
    linear_combination e4
  have hν2 : ν ^ 2 = μ / 4 := by simp only [μ]; ring
  show -((r 4 - ν ^ 2 * r 3) / (2 * ((3 : ℕ) : ℝ) + 1)) = _
  rw [hr4, hr3, hν2]; push_cast; ring

/-! ### The reversion identities -/

/-- `N` for the `θ`-reversion. -/
noncomputable def mcmNTheta (μ r : ℝ) : ℝ :=
    ((-26508331 / 82575360) * μ ^ 0 + (8206817 / 11796480) * μ ^ 1 + (-17775767 / 41287680) * μ ^ 2 + (342497 / 5898240) * μ ^ 3 + (-36907 / 16515072) * μ ^ 4 + (1723 / 82575360) * μ ^ 5) * r ^ 0 +
    ((151652219 / 264241152) * μ ^ 0 + (-56966687 / 44040192) * μ ^ 1 + (77227279 / 88080384) * μ ^ 2 + (-11161411 / 66060288) * μ ^ 3 + (1061815 / 88080384) * μ ^ 4 + (-12335 / 44040192) * μ ^ 5 + (275 / 264241152) * μ ^ 6) * r ^ 2 +
    ((-282564538901 / 158544691200) * μ ^ 0 + (646300793459 / 158544691200) * μ ^ 1 + (-21563463509 / 7549747200) * μ ^ 2 + (3892962775 / 6341787648) * μ ^ 3 + (-1706908691 / 31708938240) * μ ^ 4 + (14813621 / 7549747200) * μ ^ 5 + (-591317 / 22649241600) * μ ^ 6 + (6389 / 158544691200) * μ ^ 7) * r ^ 4 +
    ((-1162770097 / 5872025600) * μ ^ 0 + (1916483377 / 2936012800) * μ ^ 1 + (-2278541761 / 2936012800) * μ ^ 2 + (1151264797 / 2936012800) * μ ^ 3 + (-4532233 / 58720256) * μ ^ 4 + (19499171 / 2936012800) * μ ^ 5 + (-718727 / 2936012800) * μ ^ 6 + (9871 / 2936012800) * μ ^ 7 + (-59 / 5872025600) * μ ^ 8) * r ^ 6 +
    ((3990892914401 / 6313601925120) * μ ^ 0 + (-66545928760621 / 31568009625600) * μ ^ 1 + (4036404380041 / 1578400481280) * μ ^ 2 + (-10624315653577 / 7892002406400) * μ ^ 3 + (4633282888987 / 15784004812800) * μ ^ 4 + (-13597566793 / 450971566080) * μ ^ 5 + (11725615529 / 7892002406400) * μ ^ 6 + (-7191503 / 225485783040) * μ ^ 7 + (7463693 / 31568009625600) * μ ^ 8 + (-15749 / 31568009625600) * μ ^ 9) * r ^ 8 +
    ((-8688819851881 / 7516192768000) * μ ^ 0 + (208054062912811 / 52613349376000) * μ ^ 1 + (-3291362162367 / 657666867200) * μ ^ 2 + (37530913258399 / 13153337344000) * μ ^ 3 + (-19371147173033 / 26306674688000) * μ ^ 4 + (2510214990669 / 26306674688000) * μ ^ 5 + (-12003225767 / 1879048192000) * μ ^ 6 + (555646303 / 2630667468800) * μ ^ 7 + (-23284833 / 7516192768000) * μ ^ 8 + (761171 / 52613349376000) * μ ^ 9 + (-269 / 13153337344000) * μ ^ 10) * r ^ 10 +
    ((-124572307684813 / 1346901744025600) * μ ^ 0 + (540522531639703 / 1346901744025600) * μ ^ 1 + (-921736444485979 / 1346901744025600) * μ ^ 2 + (773486375189961 / 1346901744025600) * μ ^ 3 + (-163505080520961 / 673450872012800) * μ ^ 4 + (32833263737859 / 673450872012800) * μ ^ 5 + (-3352186598379 / 673450872012800) * μ ^ 6 + (178731439017 / 673450872012800) * μ ^ 7 + (-9735177441 / 1346901744025600) * μ ^ 8 + (125030707 / 1346901744025600) * μ ^ 9 + (-125651 / 269380348805120) * μ ^ 10 + (209 / 269380348805120) * μ ^ 11) * r ^ 12 +
    ((454443249783291 / 2155042790440960) * μ ^ 0 + (-499594952886741 / 538760697610240) * μ ^ 1 + (347691473198199 / 215504279044096) * μ ^ 2 + (-753704930633673 / 538760697610240) * μ ^ 3 + (270458912410209 / 431008558088192) * μ ^ 4 + (-5442960779091 / 38482906972160) * μ ^ 5 + (9173226050901 / 538760697610240) * μ ^ 6 + (-60633198153 / 53876069761024) * μ ^ 7 + (86817312117 / 2155042790440960) * μ ^ 8 + (-11527851 / 15393162788864) * μ ^ 9 + (203697 / 30786325577728) * μ ^ 10 + (-2745 / 107752139522048) * μ ^ 11 + (15 / 431008558088192) * μ ^ 12) * r ^ 14 +
    ((-53044214218957837 / 96545917011755008) * μ ^ 0 + (235344992097541849 / 96545917011755008) * μ ^ 1 + (-29640070657951533 / 6896136929411072) * μ ^ 2 + (183816715956997075 / 48272958505877504) * μ ^ 3 + (-24470461780294265 / 13792273858822144) * μ ^ 4 + (41460116648907627 / 96545917011755008) * μ ^ 5 + (-1386931773151881 / 24136479252938752) * μ ^ 6 + (106510021907193 / 24136479252938752) * μ ^ 7 + (-18885240260955 / 96545917011755008) * μ ^ 8 + (67679982505 / 13792273858822144) * μ ^ 9 + (-3161267075 / 48272958505877504) * μ ^ 10 + (2850525 / 6896136929411072) * μ ^ 11 + (-115625 / 96545917011755008) * μ ^ 12 + (125 / 96545917011755008) * μ ^ 13) * r ^ 16

/-- `N` for the `φ`-reversion. -/
noncomputable def mcmNPhi (μ r : ℝ) : ℝ :=
    ((-2314251 / 1835008) * μ ^ 0 + (1980009 / 1310720) * μ ^ 1 + (-1136059 / 4587520) * μ ^ 2 + (-33751 / 5898240) * μ ^ 3 + (303173 / 82575360) * μ ^ 4 + (1723 / 82575360) * μ ^ 5) * r ^ 0 +
    ((41650443 / 29360128) * μ ^ 0 + (-247614309 / 73400320) * μ ^ 1 + (47326159 / 20971520) * μ ^ 2 + (-100934459 / 330301440) * μ ^ 3 + (1106699 / 440401920) * μ ^ 4 + (32379 / 73400320) * μ ^ 5 + (275 / 264241152) * μ ^ 6) * r ^ 2 +
    ((-3159181197 / 838860800) * μ ^ 0 + (51911872353 / 5872025600) * μ ^ 1 + (-38455770399 / 5872025600) * μ ^ 2 + (83983413989 / 52848230400) * μ ^ 3 + (-728614003 / 6341787648) * μ ^ 4 + (18732107 / 52848230400) * μ ^ 5 + (301237 / 7549747200) * μ ^ 6 + (6389 / 158544691200) * μ ^ 7) * r ^ 4 +
    ((6958566711 / 5872025600) * μ ^ 0 + (-9361902159 / 2936012800) * μ ^ 1 + (1160439309 / 419430400) * μ ^ 2 + (-323129373 / 419430400) * μ ^ 3 + (-9154273 / 4404019200) * μ ^ 4 + (84445913 / 8808038400) * μ ^ 5 + (-84785 / 352321536) * μ ^ 6 + (-15577 / 2936012800) * μ ^ 7 + (-59 / 5872025600) * μ ^ 8) * r ^ 6 +
    ((-33578496583173 / 10522669875200) * μ ^ 0 + (88103617932177 / 10522669875200) * μ ^ 1 + (-19353850829541 / 2630667468800) * μ ^ 2 + (6176993765109 / 2630667468800) * μ ^ 3 + (-805831251339 / 5261334937600) * μ ^ 4 + (-49816827901 / 2254857830400) * μ ^ 5 + (4048385993 / 1578400481280) * μ ^ 6 + (-18815329 / 375809638400) * μ ^ 7 + (-11672231 / 31568009625600) * μ ^ 8 + (-15749 / 31568009625600) * μ ^ 9) * r ^ 8 +
    ((184222355541453 / 52613349376000) * μ ^ 0 + (-727989926390397 / 52613349376000) * μ ^ 1 + (490717734111 / 26306674688) * μ ^ 2 + (-129805193559549 / 13153337344000) * μ ^ 3 + (8466621066983 / 5261334937600) * μ ^ 4 + (-1403783438707 / 26306674688000) * μ ^ 5 + (-81623718417 / 13153337344000) * μ ^ 6 + (1051116523 / 2630667468800) * μ ^ 7 + (-273678731 / 52613349376000) * μ ^ 8 + (-1174533 / 52613349376000) * μ ^ 9 + (-269 / 13153337344000) * μ ^ 10) * r ^ 10 +
    ((-269934017391063 / 192414534860800) * μ ^ 0 + (5260379638538799 / 1346901744025600) * μ ^ 1 + (-4688384129613423 / 1346901744025600) * μ ^ 2 + (146447762497551 / 192414534860800) * μ ^ 3 + (218024422840107 / 673450872012800) * μ ^ 4 + (-79876749722613 / 673450872012800) * μ ^ 5 + (333729542297 / 26938034880512) * μ ^ 6 + (-286381759367 / 673450872012800) * μ ^ 7 + (-1207411109 / 1346901744025600) * μ ^ 8 + (228987979 / 1346901744025600) * μ ^ 9 + (4009 / 5497558138880) * μ ^ 10 + (209 / 269380348805120) * μ ^ 11) * r ^ 12 +
    ((5048233125100299 / 2155042790440960) * μ ^ 0 + (-3865915559946249 / 538760697610240) * μ ^ 1 + (7910258318017947 / 1077521395220480) * μ ^ 2 + (-1247790641570397 / 538760697610240) * μ ^ 3 + (-957047928302331 / 2155042790440960) * μ ^ 4 + (80203500913383 / 269380348805120) * μ ^ 5 + (-26457998829699 / 538760697610240) * μ ^ 6 + (188716584963 / 53876069761024) * μ ^ 7 + (-223051036347 / 2155042790440960) * μ ^ 8 + (67315455 / 107752139522048) * μ ^ 9 + (395049 / 30786325577728) * μ ^ 10 + (4275 / 107752139522048) * μ ^ 11 + (15 / 431008558088192) * μ ^ 12) * r ^ 14 +
    ((-481591870024378761 / 96545917011755008) * μ ^ 0 + (1512101335258123209 / 96545917011755008) * μ ^ 1 + (-16466905688535063 / 985162418487296) * μ ^ 2 + (286836024570282891 / 48272958505877504) * μ ^ 3 + (1323576685145565 / 1970324836974592) * μ ^ 4 + (-67829232849111477 / 96545917011755008) * μ ^ 5 + (3445273175023779 / 24136479252938752) * μ ^ 6 + (-322817307258031 / 24136479252938752) * μ ^ 7 + (60705083836065 / 96545917011755008) * μ ^ 8 + (-188253851655 / 13792273858822144) * μ ^ 9 + (3727502225 / 48272958505877504) * μ ^ 10 + (5633925 / 6896136929411072) * μ ^ 11 + (178875 / 96545917011755008) * μ ^ 12 + (125 / 96545917011755008) * μ ^ 13) * r ^ 16

theorem mcmP_theta (μ r : ℝ) :
    mcmP ((μ - 1) / 8) ((μ - 1) * (μ - 25) / 384) ((μ - 1) * (μ ^ 2 - 114 * μ + 1073) / 5120)
      ((μ - 1) * (5 * μ ^ 3 - 1535 * μ ^ 2 + 54703 * μ - 375733) / 229376)
      (-(μ - 1) / 8) (-(4 * (μ - 1) * (7 * μ - 31)) / (3 * 8 ^ 3))
      (-(32 * (μ - 1) * (83 * μ ^ 2 - 982 * μ + 3779)) / (15 * 8 ^ 5))
      (-(64 * (μ - 1) * (6949 * μ ^ 3 - 153855 * μ ^ 2 + 1585743 * μ - 6277237)) / (105 * 8 ^ 7)) r =
      r ^ 9 * mcmNTheta μ r := by
  simp only [mcmP, mcmW, mcmU, mcmNTheta]; ring

theorem mcmP_phi (μ r : ℝ) :
    mcmP ((μ + 3) / 8) ((μ ^ 2 + 46 * μ - 63) / 384) ((μ ^ 3 + 185 * μ ^ 2 - 2053 * μ + 1899) / 5120)
      ((5 * μ ^ 4 + 2380 * μ ^ 3 - 88354 * μ ^ 2 + 629196 * μ - 543483) / 229376)
      (-(μ + 3) / 8) (-(4 * (7 * μ ^ 2 + 82 * μ - 9)) / (3 * 8 ^ 3))
      (-(32 * (83 * μ ^ 3 + 2075 * μ ^ 2 - 3039 * μ + 3537)) / (15 * 8 ^ 5))
      (-(64 * (6949 * μ ^ 4 + 296492 * μ ^ 3 - 1248002 * μ ^ 2 + 7414380 * μ - 5853627)) /
        (105 * 8 ^ 7)) r =
      r ^ 9 * mcmNPhi μ r := by
  simp only [mcmP, mcmW, mcmU, mcmNPhi]; ring

/-! ### McMahon's right-hand sides -/

/-- The right side of 10.21.19 (`μ = 4ν²`). -/
noncomputable def mcmahonA (μ a : ℝ) : ℝ :=
  a - (μ - 1) / (8 * a) - 4 * (μ - 1) * (7 * μ - 31) / (3 * (8 * a) ^ 3) -
    32 * (μ - 1) * (83 * μ ^ 2 - 982 * μ + 3779) / (15 * (8 * a) ^ 5) -
    64 * (μ - 1) * (6949 * μ ^ 3 - 153855 * μ ^ 2 + 1585743 * μ - 6277237) / (105 * (8 * a) ^ 7)

/-- The right side of 10.21.20 (`μ = 4ν²`). -/
noncomputable def mcmahonB (μ b : ℝ) : ℝ :=
  b - (μ + 3) / (8 * b) - 4 * (7 * μ ^ 2 + 82 * μ - 9) / (3 * (8 * b) ^ 3) -
    32 * (83 * μ ^ 3 + 2075 * μ ^ 2 - 3039 * μ + 3537) / (15 * (8 * b) ^ 5) -
    64 * (6949 * μ ^ 4 + 296492 * μ ^ 3 - 1248002 * μ ^ 2 + 7414380 * μ - 5853627) /
      (105 * (8 * b) ^ 7)

theorem continuous_mcmNTheta (μ : ℝ) : Continuous (mcmNTheta μ) := by
  unfold mcmNTheta; fun_prop

theorem continuous_mcmNPhi (μ : ℝ) : Continuous (mcmNPhi μ) := by
  unfold mcmNPhi; fun_prop

/-- **DLMF 10.21.19** for `ρ_ν(t)`, `t → ∞`: with `a = (t + ν/2 − 1/4)π`, `μ = 4ν²`,
`ρ_ν(t) = a − (μ−1)/(8a) − 4(μ−1)(7μ−31)/(3(8a)³) − 32(μ−1)(83μ²−982μ+3779)/(15(8a)⁵) −
64(μ−1)(6949μ³−153855μ²+1585743μ−6277237)/(105(8a)⁷) + O(a^{−9})`. -/
theorem dlmf_10_21_19_rho {ν : ℝ} (hν : 0 ≤ ν) : ∃ C T : ℝ, ∀ t, T ≤ t →
    0 < (t + ν / 2 - 1 / 4) * π ∧
      |besselRho ν t - mcmahonA (4 * ν ^ 2) ((t + ν / 2 - 1 / 4) * π)| ≤
        C / ((t + ν / 2 - 1 / 4) * π) ^ 9 := by
  set μ := 4 * ν ^ 2 with hμ
  obtain ⟨C0, R0, -, hθ⟩ := dlmf_10_18_18 hν 4
  obtain ⟨c0e, c1e, c2e, c3e⟩ := dlmf_10_18_18_coeffs ν
  have hg : ∀ x, R0 ≤ x → |besselTheta ν x - (mcmF ((μ - 1) / 8) ((μ - 1) * (μ - 25) / 384)
      ((μ - 1) * (μ ^ 2 - 114 * μ + 1073) / 5120)
      ((μ - 1) * (5 * μ ^ 3 - 1535 * μ ^ 2 + 54703 * μ - 375733) / 229376) x +
        -((ν / 2 + 1 / 4) * π))| ≤ C0 / x ^ 9 := by
    intro x hx
    have h := hθ x hx
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c0e, c1e, c2e, c3e] at h
    norm_num at h
    convert h using 3
    simp only [mcmF]; ring
  have hρ : ∀ᶠ t in atTop, besselTheta ν (besselRho ν t) =
      (t + ν / 2 - 1 / 4) * π + -((ν / 2 + 1 / 4) * π) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [(besselRho_spec hν ht).2]; ring
  have hinf : Tendsto (besselRho ν) atTop atTop := by
    refine tendsto_atTop.2 fun X => ?_
    set X' := max X 1
    have hX' : 0 < X' := lt_of_lt_of_le one_pos (le_max_right _ _)
    filter_upwards [eventually_gt_atTop ((besselTheta ν X' + π / 2) / π), eventually_gt_atTop 0]
      with t h1 h2
    by_contra hlt
    push Not at hlt
    obtain ⟨hρ0, hρθ⟩ := besselRho_spec hν h2
    have := strictMonoOn_besselTheta hν (mem_Ioi.2 hρ0) (mem_Ioi.2 hX')
      (lt_of_lt_of_le hlt (le_max_left _ _))
    rw [hρθ] at this
    rw [div_lt_iff₀ Real.pi_pos] at h1
    linarith
  obtain ⟨C, T, h⟩ := mcmahon_rev (continuous_mcmNTheta μ) (mcmP_theta μ) hg hρ hinf
  refine ⟨C, T, fun t ht => ⟨(h t ht).1, ?_⟩⟩
  have e : mcmS (-(μ - 1) / 8) (-(4 * (μ - 1) * (7 * μ - 31)) / (3 * 8 ^ 3))
      (-(32 * (μ - 1) * (83 * μ ^ 2 - 982 * μ + 3779)) / (15 * 8 ^ 5))
      (-(64 * (μ - 1) * (6949 * μ ^ 3 - 153855 * μ ^ 2 + 1585743 * μ - 6277237)) / (105 * 8 ^ 7))
      ((t + ν / 2 - 1 / 4) * π) = mcmahonA μ ((t + ν / 2 - 1 / 4) * π) := by
    generalize (t + ν / 2 - 1 / 4) * π = a
    simp only [mcmS, mcmahonA]; ring
  rw [← e]; exact (h t ht).2

/-- **DLMF 10.21.19** for the zeros: `j_{ν,m}` with `a = (m + ν/2 − 1/4)π` and `y_{ν,m}` with
`a = (m + ν/2 − 3/4)π`, error `O(a^{−9})` as `m → ∞`. -/
theorem dlmf_10_21_19 {ν : ℝ} (hν : 0 ≤ ν) : ∃ C : ℝ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    |besselJZero ν m - mcmahonA (4 * ν ^ 2) ((m + ν / 2 - 1 / 4) * π)| ≤
        C / ((m + ν / 2 - 1 / 4) * π) ^ 9 ∧
      |besselYZero ν m - mcmahonA (4 * ν ^ 2) ((m + ν / 2 - 3 / 4) * π)| ≤
        C / ((m + ν / 2 - 3 / 4) * π) ^ 9 := by
  obtain ⟨C, T, h⟩ := dlmf_10_21_19_rho hν
  refine ⟨C, ⌈T⌉₊ + 1, fun m hm => ⟨?_, ?_⟩⟩
  · have hT : T ≤ (m : ℝ) := by
      have := Nat.le_ceil T
      have : ((⌈T⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at this; linarith
    exact (h m hT).2
  · have hT : T ≤ (m : ℝ) - 1 / 2 := by
      have := Nat.le_ceil T
      have : ((⌈T⌉₊ + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at this; linarith
    have := (h _ hT).2
    rw [show (m : ℝ) - 1 / 2 + ν / 2 - 1 / 4 = m + ν / 2 - 3 / 4 by ring] at this
    exact this

/-- **DLMF 10.21.20** for `σ_ν(t)`, `t → ∞`: with `b = (t + ν/2 + 1/4)π`, `μ = 4ν²`,
`σ_ν(t) = b − (μ+3)/(8b) − 4(7μ²+82μ−9)/(3(8b)³) − 32(83μ³+2075μ²−3039μ+3537)/(15(8b)⁵) −
64(6949μ⁴+296492μ³−1248002μ²+7414380μ−5853627)/(105(8b)⁷) + O(b^{−9})`. -/
theorem dlmf_10_21_20_sigma {ν : ℝ} (hν : 0 ≤ ν) : ∃ C T : ℝ, ∀ t, T ≤ t →
    0 < (t + ν / 2 + 1 / 4) * π ∧
      |besselSigma ν t - mcmahonB (4 * ν ^ 2) ((t + ν / 2 + 1 / 4) * π)| ≤
        C / ((t + ν / 2 + 1 / 4) * π) ^ 9 := by
  set μ := 4 * ν ^ 2 with hμ
  obtain ⟨C0, R0, -, hφ⟩ := dlmf_10_18_21 hν 4
  obtain ⟨c0e, c1e, c2e⟩ := dlmf_10_18_21_coeffs ν
  have c3e := besselPhiCoeff_three ν
  have hg : ∀ x, R0 ≤ x → |besselPhiD ν x - (mcmF ((μ + 3) / 8) ((μ ^ 2 + 46 * μ - 63) / 384)
      ((μ ^ 3 + 185 * μ ^ 2 - 2053 * μ + 1899) / 5120)
      ((5 * μ ^ 4 + 2380 * μ ^ 3 - 88354 * μ ^ 2 + 629196 * μ - 543483) / 229376) x +
        -((ν / 2 - 1 / 4) * π))| ≤ C0 / x ^ 9 := by
    intro x hx
    have h := hφ x hx
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, c0e, c1e, c2e, c3e] at h
    norm_num at h
    convert h using 3
    simp only [mcmF, hμ]; ring
  have hρ : ∀ᶠ t in atTop, besselPhiD ν (besselSigma ν t) =
      (t + ν / 2 + 1 / 4) * π + -((ν / 2 - 1 / 4) * π) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [(besselSigma_spec (sigmaAdm_of_pos hν ht)).2]; ring
  have hinf : Tendsto (besselSigma ν) atTop atTop := by
    refine tendsto_atTop.2 fun X => ?_
    set X' := max X (ν + 1)
    have hX' : ν < X' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    filter_upwards [eventually_gt_atTop ((besselPhiD ν X' - π / 2) / π), eventually_gt_atTop 0]
      with t h1 h2
    by_contra hlt
    push Not at hlt
    obtain ⟨hσ0, hσφ⟩ := besselSigma_spec (sigmaAdm_of_pos hν h2)
    have := strictMonoOn_besselPhiD hν (mem_Ioi.2 hσ0) (mem_Ioi.2 hX')
      (lt_of_lt_of_le hlt (le_max_left _ _))
    rw [hσφ] at this
    rw [div_lt_iff₀ Real.pi_pos] at h1
    linarith
  obtain ⟨C, T, h⟩ := mcmahon_rev (continuous_mcmNPhi μ) (mcmP_phi μ) hg hρ hinf
  refine ⟨C, T, fun t ht => ⟨(h t ht).1, ?_⟩⟩
  have e : mcmS (-(μ + 3) / 8) (-(4 * (7 * μ ^ 2 + 82 * μ - 9)) / (3 * 8 ^ 3))
      (-(32 * (83 * μ ^ 3 + 2075 * μ ^ 2 - 3039 * μ + 3537)) / (15 * 8 ^ 5))
      (-(64 * (6949 * μ ^ 4 + 296492 * μ ^ 3 - 1248002 * μ ^ 2 + 7414380 * μ - 5853627)) /
        (105 * 8 ^ 7)) ((t + ν / 2 + 1 / 4) * π) = mcmahonB μ ((t + ν / 2 + 1 / 4) * π) := by
    generalize (t + ν / 2 + 1 / 4) * π = b
    simp only [mcmS, mcmahonB]; ring
  rw [← e]; exact (h t ht).2

/-- **DLMF 10.21.20** for the zeros: `j′_{ν,m}` with `b = (m + ν/2 − 3/4)π` and `y′_{ν,m}` with
`b = (m + ν/2 − 1/4)π`, error `O(b^{−9})` as `m → ∞`. -/
theorem dlmf_10_21_20 {ν : ℝ} (hν : 0 ≤ ν) : ∃ C : ℝ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    |besselJdZero ν m - mcmahonB (4 * ν ^ 2) ((m + ν / 2 - 3 / 4) * π)| ≤
        C / ((m + ν / 2 - 3 / 4) * π) ^ 9 ∧
      |besselYdZero ν m - mcmahonB (4 * ν ^ 2) ((m + ν / 2 - 1 / 4) * π)| ≤
        C / ((m + ν / 2 - 1 / 4) * π) ^ 9 := by
  obtain ⟨C, T, h⟩ := dlmf_10_21_20_sigma hν
  refine ⟨C, ⌈T⌉₊ + 2, fun m hm => ⟨?_, ?_⟩⟩
  · have hT : T ≤ (m : ℝ) - 1 := by
      have := Nat.le_ceil T
      have : ((⌈T⌉₊ + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at this; linarith
    have := (h _ hT).2
    rw [show (m : ℝ) - 1 + ν / 2 + 1 / 4 = m + ν / 2 - 3 / 4 by ring] at this
    exact this
  · have hT : T ≤ (m : ℝ) - 1 / 2 := by
      have := Nat.le_ceil T
      have : ((⌈T⌉₊ + 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
      push_cast at this; linarith
    have := (h _ hT).2
    rw [show (m : ℝ) - 1 / 2 + ν / 2 + 1 / 4 = m + ν / 2 - 1 / 4 by ring] at this
    exact this

end Azurite.DLMF
