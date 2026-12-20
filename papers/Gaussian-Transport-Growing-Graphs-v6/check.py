"""Compile the twenty-nine modules, inspect declaration axioms and replay the compiled modules."""
import argparse, os, re, subprocess, hashlib, sys, tempfile
from pathlib import Path
srcdir = Path(__file__).resolve().parent
modules = {
  "StoppedPath": [
    "geometric",
    "path",
    "stopped"
  ],
  "LocalShell": [
    "geometric",
    "tail",
    "head",
    "prod_cap",
    "charge",
    "large",
    "crossing",
    "small",
    "power_head",
    "power_tail",
    "scale_identity",
    "fractional",
    "crossing_sum"
  ],
  "TreeCharge": [
    "root",
    "extend_pos",
    "old",
    "new",
    "aggregate",
    "large_aggregate",
    "small_aggregate"
  ],
  "LocalDeletion": [
    "deletion",
    "next_term",
    "split",
    "expansion",
    "remove"
  ],
  "ShellTaylor": [
    "high",
    "low",
    "both",
    "fractional"
  ],
  "ShellMoment": [
    "average",
    "product",
    "mixed",
    "infinite",
    "fractional_series"
  ],
  "GraphWords": [
    "child_support",
    "split_power",
    "compact_int",
    "read_cont",
    "Y_cont",
    "W_cont",
    "pair_int",
    "power_integral",
    "step",
    "recursive",
    "row_expansion"
  ],
  "FourierRemainder": [
    "derivative_L1",
    "row_derivative",
    "jet_bound",
    "mass_pos",
    "fall_pos",
    "pointwise",
    "shift",
    "shift_fit",
    "shift_fall",
    "integrable_fall",
    "majorant",
    "mem",
    "curve_hasDeriv",
    "iterates",
    "smooth",
    "row_norm",
    "curve_regular",
    "poly_fits",
    "cost_nonneg",
    "normalized",
    "rescale",
    "normalized_coe",
    "fourier_series",
    "freqJet_apply",
    "inverse_jet",
    "osc_int",
    "osc_inv",
    "rem_zero",
    "rem_succ",
    "rem_int",
    "inv_zero",
    "inv_succ",
    "remainder_coe",
    "residual_norm",
    "explicit_series"
  ],
  "UniformEstimate": [
    "uniform_bound",
    "uniform_sum"
  ],
  "SupportMoments": [
    "compact_real",
    "raw_nonneg",
    "raw_cont",
    "bill_pos",
    "load_pos",
    "rad_pos",
    "mark_le",
    "rad_mono",
    "centering",
    "prod_ceiling",
    "child_control"
  ],
  "WeightedExpectation": [
    "expected_pos",
    "power_cont",
    "bill_eq",
    "weighted_vertex",
    "weighted_raw",
    "weighted_load",
    "polynomial_shield"
  ],
  "NodeBound": [
    "ratio_nonneg",
    "avg_pos",
    "avg_bound",
    "mix_pow",
    "node_bound",
    "node_integral"
  ],
  "GraphMass": [
    "vmass_pos",
    "spread_pos",
    "spread_mono",
    "vmass_union",
    "vmass_neighbors",
    "vmass_image",
    "spread_step",
    "total_step",
    "total_spread",
    "degree_bound",
    "position_sum"
  ],
  "WordsCost": [
    "word_mass",
    "word_algebra",
    "word_budget"
  ],
  "TreeBudget": [
    "tally_pos",
    "budget_algebra",
    "node_budget",
    "tree_budget",
    "row_budget"
  ],
  "RowSeries": ["node_cont","expense_add","tree_add","tree_pos","row_series","kernel_cap","cost_bounds","kernel_series"],
  "EndpointGate": [
    "gate_nonneg",
    "gate_le",
    "gate_cont",
    "gate_head",
    "gate_tail",
    "edge_pos",
    "edge_sum",
    "edge_kernel"
  ],
  "EndpointExtraction": [
    "local_cont",
    "local_eq",
    "radius_cont",
    "last_read",
    "extraction"
  ],
  "EndpointCenter": [
    "center_list",
    "last_coeff",
    "child_refined",
    "last_sum"
  ],
  "EndpointCharge": [
    "radius_power",
    "charge_bound"
  ],
  "EndpointPayment": [
    "main_cont",
    "last_cont",
    "main_sum",
    "terminal_sum"
  ],
  "EndpointLocal": [
    "local_nonneg",
    "local_budget"
  ],
  "IntegerSeries": [
    "edge_tally_pos",
    "edge_tree_pos",
    "edge_tree_budget",
    "integer_series"
  ],
  "IntegerExpansion": [
    "error_tree",
    "integer_expansion",
    "extra_le",
    "accumulate_le",
    "row_extra_le"
  ],
  "IntegerKernel": [
    "dominated_cost",
    "fit_le",
    "integer_kernel_series"
  ],
  "Sampling": [
    "form_scale",
    "form_detect",
    "recover_mem",
    "extend_eval",
    "samples_on",
    "interpolation"
  ],
  "FormAlgebra": [
    "constant_form",
    "linear_form",
    "adjoin_form",
    "form_times_linear",
    "append_product",
    "integral_form",
    "evaluated_form"
  ],
  "GraphForms": [
    "mean_form",
    "centered_form",
    "word_form",
    "last_form",
    "extra_form",
    "top_form",
    "low_form"
  ],
  "DirectionalRow": [
    "real_linear_form",
    "phase_form",
    "phase_cap",
    "row_forms",
    "row_top_bound",
    "row_top_interpolation",
    "node_interpolation",
    "bounded_coefficients",
    "row_coefficients"
  ]
}
parser = argparse.ArgumentParser()
parser.add_argument('mathlib',type=Path,help='Pinned Mathlib git checkout with cached imports')
parser.add_argument('--fresh',action='store_true',help='Also replay transitive imports')
args = parser.parse_args()
root = args.mathlib.resolve()
env = dict(os.environ,ELAN_TOOLCHAIN='leanprover/lean4:v4.34.1')
def run(*cmd,cwd=root):
    p = subprocess.run(cmd,cwd=cwd,env=env,encoding='utf8',stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if p.returncode:
        print(p.stdout)
        p.check_returncode()
    return p.stdout.strip()
rev = run('git','rev-parse','HEAD')
if rev != 'd13f23b723b8a846827a245b89c10fc7d3f11612':
    raise SystemExit('Incorrect Mathlib revision')
print('Mathlib',rev)
version=run('lean','--version')
print(version)
if 'version 4.34.1' not in version: raise SystemExit('Incorrect Lean release')

paths=run('lake','env',sys.executable,'-c','import os;print(os.environ["LEAN_PATH"])').splitlines()[-1].split(os.pathsep)
with tempfile.TemporaryDirectory() as td:
    wd=Path(td)
    env['LEAN_PATH']=os.pathsep.join([str(wd)]+[str((root/p).resolve()) for p in paths if p])

    import threading
    mutex=threading.Lock()
    def report(*parts):
        with mutex:
            print(*parts,flush=True)
    def compile_module(name):
        expected=modules[name]
        src=srcdir/(name+'.lean')
        content=src.read_bytes()
        code=content.decode('utf8')
        report(hashlib.sha256(content).hexdigest(),src.name)
        if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|sorryAx)\b',code):
            raise SystemExit('Inspect prohibited token')
        if set(re.findall(r'^theorem (\w+)',code,re.M))!=set(expected):
            raise SystemExit('Theorem list changed')
        (wd/src.name).write_bytes(content)
        out=run('lean','-j4','-DwarningAsError=true','-o',name+'.olean',src.name,cwd=wd)
        report(out)
        namespace='Kernel' if name in ('GraphWords','FourierRemainder','UniformEstimate','SupportMoments','WeightedExpectation','NodeBound','GraphMass','WordsCost','TreeBudget','RowSeries','EndpointGate','EndpointExtraction','EndpointCenter','EndpointCharge','EndpointPayment','EndpointLocal','IntegerSeries','IntegerExpansion','IntegerKernel','Sampling','FormAlgebra','GraphForms','DirectionalRow') else name
        reports=re.findall(r"'"+namespace+r"\.([^']+)' depends on axioms:\s*\[([^\]]*)\]",out)
        if {n for n,_ in reports}!=set(expected) or len(reports)!=len(expected):
            raise SystemExit('Missing declaration report')
        for n,ds in reports:
            if set(map(str.strip,ds.split(',')))-{'propext','Classical.choice','Quot.sound'}:
                raise SystemExit('Unexpected axioms for '+n)
    def replay_module(name):
        replay=run('leanchecker','-v',*(['--fresh'] if args.fresh else []),name,cwd=wd)
        if 'replaying '+name not in replay: raise SystemExit('Missing replay')
        report('replaying',name)
    from concurrent.futures import ThreadPoolExecutor
    batches = [('StoppedPath','LocalShell','LocalDeletion'),('TreeCharge','ShellTaylor','GraphWords'),
               ('ShellMoment',),('FourierRemainder',),('UniformEstimate',),('SupportMoments',),
               ('WeightedExpectation','GraphMass'),('NodeBound','WordsCost'),('TreeBudget',),('RowSeries',),
               ('EndpointGate',),('EndpointExtraction',),('EndpointCenter','EndpointCharge'),
               ('EndpointPayment',),('EndpointLocal',),('IntegerSeries',),('IntegerExpansion',),
               ('IntegerKernel',),('Sampling',),('FormAlgebra',),('GraphForms',),('DirectionalRow',)]
    if {m for batch in batches for m in batch} != set(modules):
        raise SystemExit('Missing build target')
    with ThreadPoolExecutor(max_workers=3) as compiler, ThreadPoolExecutor(max_workers=2) as checker:
        checks=[]
        for batch in batches:
            list(compiler.map(compile_module,batch))
            checks.extend(checker.submit(replay_module,name) for name in batch)
        for job in checks:
            job.result()
    print('Audit passed.',sum(map(len,modules.values())),'declarations. Fresh imports:',args.fresh)
