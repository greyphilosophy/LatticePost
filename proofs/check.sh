#!/bin/sh
# Lean writes compiled modules only to a temporary directory.
set -eu
cd "$(dirname "$0")"
wire=false
audit=false
for arg in "$@"; do
    case "$arg" in
        --wire) wire=true ;;
        --audit) audit=true ;;
        *) echo "usage: sh proofs/check.sh [--wire] [--audit]" >&2; exit 2 ;;
    esac
done
build=$(mktemp -d)
build=$(cd "$build" && pwd)
trap 'rm -rf "$build"' EXIT
mkdir "$build/Hardness"
export LEAN_PATH="$build"
lean --version
for module in LatticePost SixCodec Counts GateLimit OverlapLimit PointMass Space Ranks Bounds Modulus Interpolation \
    MaskRank MatrixRank Translation Classical Setup Residual Simulator \
    Theorem1 GameChecks Witness Distinguisher Theorem2 WideProfiles WideSimulation WideReduction WideRecovery RecoveryChecks \
    Target ForgeryGame Overlay Theorem3 WideForgery WideChecks ForgeryChecks \
    Replay Moments Collisions Kernel Solver Program Freeze Tapes Forking \
    IdealExpansion ForkChecks Selected TightFork FiberMoment ExpectedPeak \
    IdealFork WordExpansion TightChecks SecurityBudget \
    SeedBridge BridgeChecks TableBridge DirectOracle PolynomialTarget FinalRead \
    CompileStrategy DirectForgery DirectBudget DirectChecks TargetSupport \
    CoverageCounts SyndromeCounts Coverage DenseWitnesses QueryLimit \
    ChallengeRank ResponseLists ResponseTrees \
    RoundLift PublicReader PairTransfer KeyOnly OrdinaryComparison PairedTest NoSigning ExpandedComparison \
    HiddenQuery HiddenWeights QuantumOracle QuantumRejection QuantumAnnouncement QuantumProgramming QuantumBudget \
    QuantumMean QuantumPotential QuantumLayers QuantumPlay QuantumTail QuantumSwitch \
    QuantumHistory QuantumAdaptive QuantumSimulation QuantumCertificate QuantumChecks \
    QuantumFlag OddChallenge VerificationPoint QuantumForgeryGame QuantumReader QuantumPartition QuantumLift \
    QuantumReal QuantumComparison QuantumSpecial QuantumCollision QuantumForgeryChecks \
    SeedEnergy SeedMoment SeedLookup SeedStrategy SeedAdaptive SeedSetup SeedTransfer \
    SeedComparison SeedBudget SeedBytes SeedWords SeedChecks \
    StreamTable StreamView \
    StreamRoute StreamGame \
    StreamMask StreamFinite \
    StreamMonitor StreamAlarm StreamOverflow \
    StreamMoment StreamBall StreamBuffers \
    StreamComparison \
    WireRadix WireFrame \
    WireInput WireDispatch \
    WireOracle WireGame WireComparison \
    WireResponse Codec44 Recall44 Sign44 Attempt44 Adaptive44 Fixed44 Mask44 Challenge44 Bounded44 \
    Counts44 Rank44 Peak44 Simulation44 QuantumGame44 Quantum44 \
    WireHint WireSignature WirePacket Wire44 Verify44 Byte44 RetryLaw YieldNumbers WordCounts SignedWords \
    Binding44 Verdict44 Game44 Client44 Comparison44 Cost44 Finite44 \
    WordArithmetic MaskScan FinishArithmetic FinishModel Butterfly ForwardNTT InverseNTT \
    SparseChallenge ChallengeProduct Machine44 FiniteYield CompletionCells CompletionRank ActionLaw Adjustment PostBudget PostUniform \
    MagnitudeLower SquareWords \
    AbsoluteVariance Variance ProductSpread \
    ReadVariance \
    Overlap ActionSpread RowVariance \
    HintNoise JointSpread OneSided \
    HintTail HintMargin StrongerPost \
    UniformCells \
    CoordinateSwap TwoPivots MatrixPost44 MatrixPost65 RootDigits RootFibers RankLoss \
    BoxRate44 BoxRate65 GateCounts HonestYield44 HonestYield65 \
    JobCounts JobRates SharedJob SharedYield44 SharedYield65 JobGeometric Geometric44 Geometric65 WordJobs44 FiniteCompletion44 \
    Draw44 LiftWords44 WordComparison44 \
    Domain44 ByteReader44 RadixLoops RadixIndex ReadField PutField PackedLoops ByteComparison44 \
    PublicSupport QuantumTarget QuantumTargetReader WireTarget WireTargetBudget QuantumTargetChecks \
    ResourcePaths ResourceViews IssuedIndex ResourceBudget ResourceSampling \
    ColumnBound GateCone InputQueries \
    FullColumnGame FullColumnKeys FullColumnLoss FullColumnWork Conditional128 \
    DirectPlayers Direct128 \
    RoundedReader RoundedGap RoundedSeed OrdinaryBytes HonestVerification RoundedWire \
    RoundedWork Rounded128 RoundedMoments RoundedFilter RoundedTradeoff RoundedEndpoint \
    CommitmentBinding StrongStandard StrongVerdict StrongGame StrongMatrix StrongWork StrongComparison StrongPackets \
    StrongPlayer StrongSecurity \
    BaselineDecision BaselineInputs BaselineRelations \
    BaselineOrdinary BaselineSetup BaselineReady BaselineComparison BaselineMargin \
    SignerLoop SignerSplit \
    SignerHistory \
    SignerCount ScanBits ScanArray \
    SignBuffer BallWrites BallArray Call44 \
    Finish65 Machine65 \
    Packed65 Call65 \
    InputWords ByteJobs \
    HintScan HintBytes HintFinish \
    KeyFields KeyBlocks \
    KeyRound KeyValidation Import44 \
    Import65 \
    SetupBatch MatrixRead MatrixLoad \
    Initialized SetupRead \
    ExpansionTable ExpansionCount ExpansionBound \
    SetupLaw FiniteTable SetupRates \
    ExpansionTables \
    UniformBytes SetupPair SetupCompletion44 SetupCompletion65 \
    SequenceStep SequenceCount \
    SequenceReports \
    Survival SurvivalRate \
    MixedJobs \
    HeldPlan PlanStudy \
    SparseChoices SupportVolume \
    DrawVolume \
    Ceiling44 \
    Ceiling65 CapVolume \
    LargestProfiles \
    ScalarModel ScalarSource \
    ScalarProfiles ScalarField ScalarResidue \
    LoopSource \
    SourceField SourceWords SourceFor \
    SourceStore SourceStep SourceSample \
    WordLaw65 \
    WordJobs65 FiniteCompletion65 \
    RetainedTables \
    FiniteSetup44 FiniteSetup65 \
    VerifierPrefix \
    VerifiedPrefix44 \
    VerifiedPrefix65 \
    GuardMean GuardMass \
    GuardTable GuardInput Guard44 Guard65 \
    GuardGrid GuardEntries GuardNumbers GuardResults44 GuardResults65 \
    LowerGrid LowerCertificate LowerEntries \
    LowerNumbers LowerResults44 LowerResults65 \
    ByteCounts ByteTranscript44 Interval44 Interval65 \
    SourceFlow FlowSites \
    WordFacts \
    CallTraces RetryObservation \
    RecoverySource RecoveryScan RecoveryDecisions RecoveryLayout \
    RecoveryExec RecoveryLoops RecoveryCall RecoveryProgram RecoveryControl RecoveryVerifier RecoveryRelease RecoveryPath \
    CandidateSource CandidateEncode CandidateFinish CandidateRecovery CandidateGate CandidateTrace \
    WriterSource WriterStep WriterSequence WriterArray WriterModes WriterReadback WriterContract \
    HintSource HintExpressions HintStores HintProgram HintAccess HintSuffix HintChecks HintOrder HintModes HintArray HintRecovery \
    PolySource PolyWords PolyRoots PolySchedule PolyStage PolyTransform PolyAccess PolyProducts PolyArrays PolyRows PolyCoefficients PolyFinish PolyCommit PolyAttempt PolyBytes PolyRecovery \
    KeySource KeyDecode KeyCompare KeyVectors KeyRows KeyInstall KeyMatrix KeySetup KeyTrial KeyJudge KeyAccess \
    CallerSource CallerLoop CallerGate CallerRelease CallerFailure CallerTrace CallerIssue \
    LifeSource LifeControl LifeOwn LifeInstall LifeWork LifeSession LifePaired \
    MemorySource MemoryCells MemoryLayout MemoryObjects MemoryWriter MemoryAreas \
    MemoryUpdate MemoryRecovery MemoryPublish \
    MemoryVectors MemoryInstall MemoryHandles MemorySigning MemoryLifetime MemoryReuse \
    RefineTrace RefineSource RefineField \
    RefinePass RefineScan RefineFast \
    RefineDecode \
    RefineFrame RefineControl \
    RefineProvider RefineEntry RefineRecovery RefineReuse \
    RefineWriter RefinePacking RefineClear \
    RefineRelation RefineTheorems \
    RefineArray \
    RefineHints RefineMask RefineResponse RefineFinish \
    RefinePaired \
    RefineHintArray RefineFinishArray \
    Hardness/PaidBlocks Hardness/FiniteGap Hardness/Board Hardness/Claim \
    Hardness/Bridge Hardness/Compact Hardness/Control Hardness/Count \
    Hardness/Budget Hardness/Marginal Hardness/Publication Hardness/Genuine \
    Hardness/Shared Hardness/Counter Hardness/Readiness Hardness/Separation \
    Hardness/Sparse Hardness/Transcript Hardness/Joint Hardness/BatchBound \
    Hardness/AdaptiveRow Hardness/RecordBound Hardness/ExpansionTail Hardness/PacketCount \
    Hardness/ProofQuery Hardness/ZeroCall Hardness/LoggedNumbers Hardness/LoggedResponse \
    Hardness/AllChallenges Hardness/Costs Hardness/Information Hardness/Tape; do
    echo "Checking $module.lean"
    source_file="$module.lean"
    root=.
    if [ "$module" = QuantumGame44 ]; then
        source_file="$build/$module.lean"
        root="$build"
        sh quantum44.sh > "$source_file"
    fi
    lean --root="$root" -DwarningAsError=true -o "$build/$module.olean" "$source_file" > "$build/log" 2>&1 || {
        cat "$build/log"
        exit 1
    }
    cat "$build/log"
    if grep -E 'sorryAx|Lean.ofReduceBool|Lean.trustCompiler' "$build/log"; then
        exit 1
    fi
done

# Optional executable comparisons use the clean build above.
if "$wire"; then
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/wire_interface.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/recovery_path.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/refine_path.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/candidate_path.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/writer_path.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/hint_path.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/poly_path.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/key_path.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/caller_path.py
    PYTHONDONTWRITEBYTECODE=1 python3 ../tests/lifetime_path.py
fi
if "$audit"; then
    cd ../tests/proof_cost
    lean --version | grep -F 'ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05'
    lean -DwarningAsError=true --run Audit.lean
    c++ -std=c++17 -Wall -Wextra -O3 -pthread tape.cpp -o "$build/tape"
    "$build/tape" target.txt 45 "$build/all.txt" 2>"$build/tape.log" || {
        cat "$build/tape.log"
        exit 1
    }
    cat "$build/tape.log"
    python3 coverage.py "$build/tape.log"
    python3 verify.py "$build/all.txt" "$build/parsed.txt"
    lean -DwarningAsError=true --run Replay.lean target.txt "$build/parsed.txt"
    lean -DwarningAsError=true -c "$build/audit.c" AuditKt.lean
    leanc -O2 -o "$build/audit" "$build/audit.c"
    "$build/audit" "$build/all.txt"
fi
