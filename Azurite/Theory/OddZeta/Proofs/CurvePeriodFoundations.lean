/-
Copyright © 2026 Mikhail Hogrefe

Uses code adopted from the OpenAI mathematics repository (<https://github.com/openai/math>,
commit 0364b3e,
`lean/OAI/NumberTheory/Transcendence/Proofs/CurvePeriodFoundations.lean`),
ported to Lean 4.36 and adapted for Azurite,
licensed under the Apache License, Version 2.0.

     Copyright © 2026 OpenAI

This file is part of Azurite.

Azurite is free software: you can redistribute it and/or modify it under the terms of the Apache
License, Version 2.0. See <https://www.apache.org/licenses/LICENSE-2.0>.
-/

module

public import Azurite.Theory.OddZeta.Curves.ComparisonSpec
public import Azurite.Theory.OddZeta.Curves.Continuation.Spec
public import Azurite.Theory.OddZeta.Curves.Cover.RET
public import Azurite.Theory.OddZeta.Curves.Integrals.Piecewise
public import Azurite.Theory.OddZeta.Curves.Localization.CarrierSpec
public import Azurite.Theory.OddZeta.Curves.Localization.Defs
public import Azurite.Theory.OddZeta.Curves.Paths.BasisSpec
public import Azurite.Theory.OddZeta.Curves.Paths.GalRel
public import Azurite.Theory.OddZeta.Curves.Paths.Sheets
public import Azurite.Theory.OddZeta.Curves.RCost.DetCost
public import Azurite.Theory.OddZeta.Curves.Scheme.ComponentSpec
public import Azurite.Theory.OddZeta.Curves.ShrinkSpec
public import Azurite.Theory.OddZeta.Curves.Taylor.SpectralKit
public import Azurite.Theory.OddZeta.Curves.Taylor.Transfer
public import Azurite.Theory.OddZeta.Curves.Taylor.WindowKit
import Azurite.Theory.OddZeta.Curves.Connectivity
import Azurite.Theory.OddZeta.Curves.Continuation.Conclusion
import Azurite.Theory.OddZeta.Curves.Cover.Descent
import Azurite.Theory.OddZeta.Curves.Cover.Existence
import Azurite.Theory.OddZeta.Curves.Cover.Perfect
import Azurite.Theory.OddZeta.Curves.Localization.Carrier
import Azurite.Theory.OddZeta.Curves.Localization.Packet
import Azurite.Theory.OddZeta.Curves.Localization.Trace
import Azurite.Theory.OddZeta.Curves.Paths.Affine
import Azurite.Theory.OddZeta.Curves.Paths.Cuts
import Azurite.Theory.OddZeta.Curves.Paths.Riemann
import Azurite.Theory.OddZeta.Curves.Paths.SheetBounds
import Azurite.Theory.OddZeta.Curves.Perfect
import Azurite.Theory.OddZeta.Curves.RCost.Height
import Azurite.Theory.OddZeta.Curves.Taylor.SpectralProof
import Azurite.Theory.OddZeta.Curves.Taylor.TransferProof
import Azurite.Theory.OddZeta.Curves.Taylor.WindowProof

set_option linter.all false -- as in the upstream build

/-! # Curve Period Foundations -/

public section

theorem OAI.NumberTheory.ZetaValues.Curves.FreeLine.assembled :
    OAI.NumberTheory.ZetaValues.Curves.FreeLine :=
  @OAI.NumberTheory.ZetaValues.Curves.Bipartite.assemblyStepFreeLine

theorem OAI.NumberTheory.ZetaValues.Curves.Kernel.SeparatorClaim.assembled.{«u»} :
    OAI.NumberTheory.ZetaValues.Curves.Kernel.SeparatorClaim.{«u»} :=
  @OAI.NumberTheory.ZetaValues.Curves.Kernel.SeparatorClaim.assemblyStep.{«u»}

theorem OAI.NumberTheory.ZetaValues.Curves.Cover.RET.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Cover.RET :=
  @OAI.NumberTheory.ZetaValues.Curves.Cover.RET.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.FreeLine.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.Kernel.SeparatorClaim.assembled.{0})

theorem OAI.NumberTheory.ZetaValues.Curves.CurveCoord.assembled :
    OAI.NumberTheory.ZetaValues.Curves.CurveCoord :=
  @OAI.NumberTheory.ZetaValues.Curves.CurveCoord.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled :
    OAI.NumberTheory.ZetaValues.Curves.CurveTopo :=
  @OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.CurveCoord.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.Kernel.CarrierClaim.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Kernel.CarrierClaim :=
  @OAI.NumberTheory.ZetaValues.Curves.Kernel.CarrierClaim.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Curves.Cover.SpectralKit.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Cover.SpectralKit :=
  @OAI.NumberTheory.ZetaValues.Curves.Cover.SpectralKit.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Curves.Kernel.KernelClaim.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Kernel.KernelClaim :=
  @OAI.NumberTheory.ZetaValues.Curves.Kernel.KernelClaim.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.Kernel.CarrierClaim.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.Cover.Clopen.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Cover.Clopen :=
  @OAI.NumberTheory.ZetaValues.Curves.Cover.Clopen.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Curves.Cover.WindowKit.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Cover.WindowKit :=
  @OAI.NumberTheory.ZetaValues.Curves.Cover.WindowKit.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.SpectralKit.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.RCost.DetCost.assembled :
    OAI.NumberTheory.ZetaValues.Curves.RCost.DetCost :=
  @OAI.NumberTheory.ZetaValues.Curves.RCost.Short.assemblyStepHeight
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.WindowKit.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.FreeCover.assembled :
    OAI.NumberTheory.ZetaValues.Curves.FreeCover :=
  @OAI.NumberTheory.ZetaValues.Curves.FreeCover.assemblyStep

theorem OAI.NumberTheory.ZetaValues.Curves.PerfectCover.assembled :
    OAI.NumberTheory.ZetaValues.Curves.PerfectCover :=
  @OAI.NumberTheory.ZetaValues.Curves.PerfectCover.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.FreeCover.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.Perfect.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Perfect :=
  @OAI.NumberTheory.ZetaValues.Curves.Perfect.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.PerfectCover.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.CurveComponents.assembled :
    OAI.NumberTheory.ZetaValues.Curves.CurveComponents :=
  @OAI.NumberTheory.ZetaValues.Curves.CurveComponents.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.Clopen.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.ProGalois.assembled :
    OAI.NumberTheory.ZetaValues.Curves.ProGalois :=
  @OAI.NumberTheory.ZetaValues.Curves.ProGalois.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.RET.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.CurveTopo.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.CurveComponents.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.Cover.FrameSheets.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Cover.FrameSheets :=
  @OAI.NumberTheory.ZetaValues.Curves.Cover.FrameSheets.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.CurveComponents.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.ProGalois.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.Cover.HasTransferQuant.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Cover.HasTransferQuant :=
  @OAI.NumberTheory.ZetaValues.Curves.Cover.HasTransferQuant.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.WindowKit.assembled)
    (@OAI.NumberTheory.ZetaValues.Curves.RCost.DetCost.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.Cover.HasTransferQual.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Cover.HasTransferQual :=
  @OAI.NumberTheory.ZetaValues.Curves.Cover.HasTransferQual.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.Cover.HasTransferQuant.assembled)

theorem OAI.NumberTheory.ZetaValues.Curves.Continuation.ContinuationClaim.assembled :
    OAI.NumberTheory.ZetaValues.Curves.Continuation.ContinuationClaim :=
  @OAI.NumberTheory.ZetaValues.Curves.Continuation.ContinuationClaim.assemblyStep
    (@OAI.NumberTheory.ZetaValues.Curves.Kernel.KernelClaim.assembled)
