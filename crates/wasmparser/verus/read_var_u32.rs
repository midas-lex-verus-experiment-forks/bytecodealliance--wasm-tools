use vstd::prelude::*;

verus! {

// This file verifies a finite shadow model of `BinaryReader::read_var_u32`.
// The executable bridge to the production implementation lives in
// `crates/wasmparser/tests/read_var_u32_bridge.rs`.

pub enum DecodeResult {
    Ok(u32, usize),
    Eof(usize),
    TooLong(usize),
    TooLarge(usize),
}

pub enum DecodeResultView {
    Ok(nat, nat),
    Eof(nat),
    TooLong(nat),
    TooLarge(nat),
}

spec fn value2(b0: u8, b1: u8) -> nat {
    ((((b0 & 0x7f) as u32) | (((b1 & 0x7f) as u32) << 7)) as nat)
}

spec fn value3(b0: u8, b1: u8, b2: u8) -> nat {
    ((((b0 & 0x7f) as u32)
        | (((b1 & 0x7f) as u32) << 7)
        | (((b2 & 0x7f) as u32) << 14)) as nat)
}

spec fn value4(b0: u8, b1: u8, b2: u8, b3: u8) -> nat {
    ((((b0 & 0x7f) as u32)
        | (((b1 & 0x7f) as u32) << 7)
        | (((b2 & 0x7f) as u32) << 14)
        | (((b3 & 0x7f) as u32) << 21)) as nat)
}

spec fn value5(b0: u8, b1: u8, b2: u8, b3: u8, b4: u8) -> nat {
    ((((b0 & 0x7f) as u32)
        | (((b1 & 0x7f) as u32) << 7)
        | (((b2 & 0x7f) as u32) << 14)
        | (((b3 & 0x7f) as u32) << 21)
        | ((b4 as u32) << 28)) as nat)
}

spec fn reaches_fifth(bytes: Seq<u8>) -> bool {
    bytes.len() >= 4
        && bytes[0] >= 128
        && bytes[1] >= 128
        && bytes[2] >= 128
        && bytes[3] >= 128
}

spec fn fifth_success_case(bytes: Seq<u8>) -> bool {
    bytes.len() >= 5 && reaches_fifth(bytes) && bytes[4] < 16
}

spec fn too_long_case(bytes: Seq<u8>) -> bool {
    bytes.len() >= 5 && reaches_fifth(bytes) && bytes[4] >= 128
}

spec fn too_large_case(bytes: Seq<u8>) -> bool {
    bytes.len() >= 5 && reaches_fifth(bytes) && bytes[4] < 128 && bytes[4] >= 16
}

spec fn decode_var_u32_spec(bytes: Seq<u8>) -> DecodeResultView {
    if bytes.len() == 0 {
        DecodeResultView::Eof(0)
    } else {
        let b0 = bytes[0];
        if b0 < 128 {
            DecodeResultView::Ok(b0 as nat, 1)
        } else if bytes.len() == 1 {
            DecodeResultView::Eof(1)
        } else {
            let b1 = bytes[1];
            if b1 < 128 {
                DecodeResultView::Ok(value2(b0, b1), 2)
            } else if bytes.len() == 2 {
                DecodeResultView::Eof(2)
            } else {
                let b2 = bytes[2];
                if b2 < 128 {
                    DecodeResultView::Ok(value3(b0, b1, b2), 3)
                } else if bytes.len() == 3 {
                    DecodeResultView::Eof(3)
                } else {
                    let b3 = bytes[3];
                    if b3 < 128 {
                        DecodeResultView::Ok(value4(b0, b1, b2, b3), 4)
                    } else if bytes.len() == 4 {
                        DecodeResultView::Eof(4)
                    } else {
                        let b4 = bytes[4];
                        if b4 < 16 {
                            DecodeResultView::Ok(value5(b0, b1, b2, b3, b4), 5)
                        } else if b4 >= 128 {
                            DecodeResultView::TooLong(5)
                        } else {
                            DecodeResultView::TooLarge(5)
                        }
                    }
                }
            }
        }
    }
}

spec fn view(out: DecodeResult) -> DecodeResultView {
    match out {
        DecodeResult::Ok(value, consumed) => DecodeResultView::Ok(value as nat, consumed as nat),
        DecodeResult::Eof(consumed) => DecodeResultView::Eof(consumed as nat),
        DecodeResult::TooLong(consumed) => DecodeResultView::TooLong(consumed as nat),
        DecodeResult::TooLarge(consumed) => DecodeResultView::TooLarge(consumed as nat),
    }
}

proof fn spec_classifies_fifth_byte(bytes: Seq<u8>)
    ensures
        fifth_success_case(bytes) ==> decode_var_u32_spec(bytes)
            == DecodeResultView::Ok(value5(bytes[0], bytes[1], bytes[2], bytes[3], bytes[4]), 5),
        too_long_case(bytes) ==> decode_var_u32_spec(bytes) == DecodeResultView::TooLong(5),
        too_large_case(bytes) ==> decode_var_u32_spec(bytes) == DecodeResultView::TooLarge(5),
{
    if fifth_success_case(bytes) {
        let b4 = bytes[4];
        assert(bytes.len() >= 5);
        assert(reaches_fifth(bytes));
        assert(bytes[0] >= 128);
        assert(bytes[1] >= 128);
        assert(bytes[2] >= 128);
        assert(bytes[3] >= 128);
        assert(b4 < 16);
        assert(decode_var_u32_spec(bytes)
            == DecodeResultView::Ok(value5(bytes[0], bytes[1], bytes[2], bytes[3], bytes[4]), 5));
    }
    if too_long_case(bytes) {
        let b4 = bytes[4];
        assert(bytes.len() >= 5);
        assert(reaches_fifth(bytes));
        assert(bytes[0] >= 128);
        assert(bytes[1] >= 128);
        assert(bytes[2] >= 128);
        assert(bytes[3] >= 128);
        assert(b4 >= 128);
        assert(!(b4 < 16));
        assert(decode_var_u32_spec(bytes) == DecodeResultView::TooLong(5));
    }
    if too_large_case(bytes) {
        let b4 = bytes[4];
        assert(bytes.len() >= 5);
        assert(reaches_fifth(bytes));
        assert(bytes[0] >= 128);
        assert(bytes[1] >= 128);
        assert(bytes[2] >= 128);
        assert(bytes[3] >= 128);
        assert(b4 < 128);
        assert(b4 >= 16);
        assert(decode_var_u32_spec(bytes) == DecodeResultView::TooLarge(5));
    }
}

fn decode_var_u32_model(bytes: &[u8]) -> (out: DecodeResult)
    ensures
        view(out) == decode_var_u32_spec(bytes@),
{
    if bytes.len() == 0 {
        return DecodeResult::Eof(0);
    }
    let b0 = bytes[0];
    if b0 < 128 {
        return DecodeResult::Ok(b0 as u32, 1);
    }
    if bytes.len() == 1 {
        return DecodeResult::Eof(1);
    }
    let b1 = bytes[1];
    let value2_exec = u32::from(b0 & 0x7f) | (u32::from(b1 & 0x7f) << 7);
    if b1 < 128 {
        assert(value2_exec as nat == value2(b0, b1));
        return DecodeResult::Ok(value2_exec, 2);
    }
    if bytes.len() == 2 {
        return DecodeResult::Eof(2);
    }
    let b2 = bytes[2];
    let value3_exec = value2_exec | (u32::from(b2 & 0x7f) << 14);
    if b2 < 128 {
        assert(value3_exec as nat == value3(b0, b1, b2));
        return DecodeResult::Ok(value3_exec, 3);
    }
    if bytes.len() == 3 {
        return DecodeResult::Eof(3);
    }
    let b3 = bytes[3];
    let value4_exec = value3_exec | (u32::from(b3 & 0x7f) << 21);
    if b3 < 128 {
        assert(value4_exec as nat == value4(b0, b1, b2, b3));
        return DecodeResult::Ok(value4_exec, 4);
    }
    if bytes.len() == 4 {
        return DecodeResult::Eof(4);
    }
    let b4 = bytes[4];
    if b4 < 16 {
        let value5_exec = value4_exec | (u32::from(b4) << 28);
        assert(value5_exec as nat == value5(b0, b1, b2, b3, b4));
        DecodeResult::Ok(value5_exec, 5)
    } else if b4 >= 128 {
        DecodeResult::TooLong(5)
    } else {
        DecodeResult::TooLarge(5)
    }
}

fn main() {
    let _ = decode_var_u32_model(&[]);
}

}
