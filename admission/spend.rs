//! Compare the core arena with C, then exercise the public spending interface separately.
use std::io::{self, Read, Write};

use simplicity::bit_machine::ExecutionError;
use simplicity::elements::{self, confidential};
use simplicity::jet::Elements;
use simplicity::jet::elements::{ElementsEnv, ElementsUtxo};
use simplicity::{BitIter, Cmr, RedeemNode, SpendError};
use simplicity_core::admission::{self, HIDDEN_BOUNDS};
use simplicity_core::codec::{self, BitReader, Mode, Profile, WireNode};
use simplicity_core::infer::{self, EMPTY_BRANCH, EMPTY_VAR};
use simplicity_core::jets::elements::ELEMENTS_JET_COUNT;
use simplicity_core::node::{Node, NodeRoots, OP_CASE, OP_UNIT};
use simplicity_core::types::ty_unit_entry;

const EMPTY_NODE: Node = Node {
    op: OP_UNIT,
    left: 0,
    right: 0,
    src_ty: 0,
    tgt_ty: 0,
    aux0: 0,
    aux1: 0,
    aux2: 0,
};
const EMPTY_ROOTS: NodeRoots = NodeRoots {
    cmr: [0; 32],
    imr: [0; 32],
    ihr: [0; 32],
    amr: [0; 32],
};

fn hex(data: &[u8]) -> String {
    data.iter().map(|b| format!("{b:02x}")).collect()
}

fn fixture(label: &str, rows: &[(u32, u32, u32)]) {
    encode(label, rows, &[0x80]);
}

fn encode(label: &str, rows: &[(u32, u32, u32)], words: &[u8]) {
    let wire: Vec<_> = rows
        .iter()
        .map(|&(tag, left, right)| WireNode { tag, left, right })
        .collect();
    let mut bytes = vec![0; 40 * wire.len() + words.len()];
    let size = codec::encode_profile(
        &wire,
        &[[0x55; 32]],
        words,
        Mode::Redeem,
        Profile::Elements,
        &mut vec![0; wire.len()],
        &mut bytes,
    )
    .unwrap();
    println!("{label} {}", hex(&bytes[..size.div_ceil(8) as usize]));
}

fn word_fixtures() {
    use codec::{COMP, UNIT, WORD};
    for exponent in 0..=12 {
        let rows = [(WORD, 0, exponent), (UNIT, 0, 0), (COMP, 0, 1)];
        let bits = 1usize << exponent;
        if bits <= 8 {
            // Exercise every entry of the C scribe table.
            for value in 0..(1usize << bits) {
                encode(
                    &format!("word-{bits}-{value}"),
                    &rows,
                    &[(value << (8 - bits)) as u8],
                );
            }
        } else {
            let data: Vec<_> = (0..bits / 8).map(|i| (37 * i + 19) as u8).collect();
            encode(&format!("word-{bits}"), &rows, &data);
        }
    }
}

fn fixtures() {
    word_fixtures();
    use codec::{
        CASE, COMP, DISCONNECT, DROP, HIDDEN, IDEN, INJL, INJR, JET, PAIR, TAKE, UNIT, WITNESS,
        WORD,
    };
    let unit = (UNIT, 0, 0);
    let witness = (WITNESS, 0, 0);
    let hidden = (HIDDEN, 0, 0);
    fixture("identity", &[(IDEN, 0, 0)]);
    fixture("constant", &[(WORD, 0, 0), (JET, 0, 0), (COMP, 0, 1)]);
    fixture("case", &[witness, unit, (CASE, 1, 1), (COMP, 0, 2)]);
    fixture(
        "assert-left",
        &[witness, unit, hidden, (CASE, 1, 2), (COMP, 0, 3)],
    );
    fixture(
        "assert-right",
        &[witness, hidden, unit, (CASE, 1, 2), (COMP, 0, 3)],
    );
    fixture(
        "disconnect",
        &[
            unit,
            (PAIR, 0, 0),
            (IDEN, 0, 0),
            (DISCONNECT, 1, 2),
            unit,
            (COMP, 3, 4),
        ],
    );
    fixture(
        "exact-wu",
        &[
            unit,
            (PAIR, 0, 0),
            (TAKE, 0, 0),
            (COMP, 1, 2),
            (COMP, 3, 0),
            (COMP, 4, 0),
        ],
    );

    // Run the very same CASE twice, first through the left and then through the right.
    fixture(
        "both-sides",
        &[
            unit,
            (INJL, 0, 0),
            (PAIR, 1, 0),
            (TAKE, 0, 0),
            (DROP, 0, 0),
            (CASE, 3, 4),
            (COMP, 2, 5),
            (INJR, 0, 0),
            (PAIR, 7, 0),
            (COMP, 8, 5),
            (PAIR, 6, 9),
            unit,
            (COMP, 10, 11),
        ],
    );

    // Sharing doubles the width or the cost without an exponentially large fixture.
    for (name, depth) in [("memory", 23), ("width-limit", 31), ("width-clipped", 32)] {
        let mut wide = vec![(WORD, 0, 0)];
        wide.extend((0..depth).map(|i| (PAIR, i, i)));
        wide.extend([unit, (COMP, depth, depth + 1)]);
        fixture(name, &wide);
    }
    let mut expensive = vec![unit];
    expensive.extend((0..26).map(|i| (COMP, i, i)));
    fixture("saturation", &expensive);

    for id in 0..ELEMENTS_JET_COUNT {
        fixture(
            &format!("jet-{id}"),
            &[
                witness,
                (JET, id as u32, 0),
                (COMP, 0, 1),
                unit,
                (COMP, 2, 3),
            ],
        );
    }
}

fn coverage() {
    for op in [OP_UNIT, OP_CASE] {
        let nodes = [Node { op, ..EMPTY_NODE }];
        for flags in 0..=255u8 {
            match admission::check_coverage(&nodes, 1, &[flags >> 4]) {
                Ok(()) => print!("1"),
                Err(admission::AdmissionError::AntiDos) => print!("0"),
                result => panic!("unexpected coverage result {result:?}"),
            }
        }
    }
}

fn analyze(program: &[u8], witness: &[u8], bits: u32) -> Result<u32, infer::InferError> {
    let n = codec::decode_natural(&mut BitReader::new(0), program).unwrap() as usize;
    let vars = infer::PREDEFINED as usize + 6 * n;
    let mut types = vec![ty_unit_entry(); vars];
    let mut tmrs = vec![[0; 32]; vars + n];
    let mut nodes = vec![EMPTY_NODE; n];
    let mut roots = vec![EMPTY_ROOTS; n];

    // Expression mode keeps the row comparison available even for an unshared disclosure.
    let used = infer::assemble_elements_program_into(
        program,
        witness,
        Mode::Expression,
        &mut vec![codec::EMPTY_WIRE; n],
        &mut vec![[0; 32]; n],
        &mut vec![EMPTY_VAR; vars],
        &mut vec![0; 2 * vars + 2],
        &mut vec![EMPTY_BRANCH; vars],
        &mut vec![0; n],
        &mut types,
        &mut tmrs,
        &mut nodes,
        &mut roots,
        &mut vec![0; 1 << 20],
    )?;
    nodes.truncate(used.nodes);
    roots.truncate(used.nodes);
    types.truncate(used.types);

    for (node, hashes) in nodes.iter().zip(&roots) {
        let (a, b) = (node.src_ty as usize, node.tgt_ty as usize);
        println!(
            "{} {} {}{}{}{}{}",
            types[a].bit_width,
            types[b].bit_width,
            hex(&tmrs[a]),
            hex(&tmrs[b]),
            hex(&hashes.cmr),
            hex(&hashes.ihr),
            hex(&hashes.amr)
        );
    }
    let t = admission::consensus_bounds_profile_into(
        Profile::Elements,
        &types,
        &nodes,
        &roots,
        bits,
        &mut vec![HIDDEN_BOUNDS; used.nodes],
    )
    .unwrap();
    println!("{} {} {} {}", t.cells, t.uwords, t.frames, t.cost);
    Ok(t.cost)
}

fn environment(cmr: Cmr) -> ElementsEnv<elements::Transaction> {
    let template = ElementsEnv::dummy();
    let utxo = ElementsUtxo {
        script_pubkey: elements::Script::new(),
        asset: confidential::Asset::Null,
        value: confidential::Value::Null,
    };
    ElementsEnv::new(
        template.tx().clone(),
        vec![utxo],
        0,
        cmr,
        template.control_block().clone(),
        None,
        template.genesis_hash(),
    )
}

fn outcome(result: Result<(), SpendError>) -> &'static str {
    use SpendError::*;
    match result {
        Ok(()) => "ok",
        Err(ExecBudget) => "budget",
        Err(Overweight) => "minimum",
        Err(ExecMemory) => "memory",
        Err(AntiDos) => "coverage",
        Err(ScriptCmrMismatch) => "cmr",
        Err(Execution(ExecutionError::JetFailed(_))) => "jet",
        Err(Execution(ExecutionError::ReachedPrunedBranch(_))) => "assertion",
        other => panic!("unexpected spend result {other:?}"),
    }
}

fn spend(program: &[u8], witness: &[u8], cost: u32) {
    let node = RedeemNode::decode::<_, _, Elements>(BitIter::from(program), BitIter::from(witness))
        .expect("well-typed maximally shared disclosure");
    let env = environment(node.cmr());
    let price = u64::from(cost).div_ceil(1000);
    let max = i64::MAX as u64;
    for (lo, hi) in [
        (0, price),
        (0, price - 1),
        (price, price),
        (0, max),
        (max, max),
    ] {
        print!("{} ", outcome(env.verify_spend(&node, lo, hi)));
    }
    let mut wrong = node.cmr().to_byte_array();
    wrong[0] ^= 1;
    println!(
        "{}",
        outcome(environment(Cmr::from_byte_array(wrong)).verify_spend(&node, 0, 0))
    );
}

fn main() {
    let args: Vec<_> = std::env::args().collect();
    match args[1].as_str() {
        "fixtures" => fixtures(),
        "coverage" => coverage(),
        "metadata" => {
            let env = ElementsEnv::dummy();
            io::stdout()
                .write_all(&env.tx().txid().to_byte_array())
                .unwrap();
            io::stdout()
                .write_all(&env.control_block().serialize())
                .unwrap();
        }
        "boundary" => {
            let mut input = Vec::new();
            io::stdin().read_to_end(&mut input).unwrap();
            assert_eq!(
                analyze(&input, &[], args[2].parse().unwrap()),
                Err(infer::InferError::Type(
                    simplicity_core::types::TyError::BitWidthOverflow
                ))
            );
            let node = RedeemNode::decode::<_, _, Elements>(
                BitIter::from(input.as_slice()),
                BitIter::from(&[][..]),
            )
            .unwrap();
            let result = environment(node.cmr()).verify_spend(&node, 0, i64::MAX as u64);
            println!("{result:?}");
        }
        "program" => {
            let mut bytes = Vec::new();
            io::stdin().read_to_end(&mut bytes).unwrap();
            let (witness, program) = bytes.split_at(args[2].parse().unwrap());
            let cost = analyze(program, witness, args[3].parse().unwrap()).unwrap();
            spend(program, witness, cost);
        }
        _ => panic!("unknown mode"),
    }
}
