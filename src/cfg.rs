//! TLC configuration (.cfg) file parser (port of cfg.ts).
use crate::intern::*;
use crate::value::*;

pub struct ConstDef {
    pub name: String,
    pub value: Option<Value>,
    pub subst: Option<String>,
    pub module: Option<String>,
    pub args: Option<Vec<Value>>,
}

#[derive(Default)]
pub struct Config {
    pub constants: Vec<ConstDef>,
    pub init: Option<String>,
    pub next: Option<String>,
    pub spec: Option<String>,
    pub invariants: Vec<String>,
    pub properties: Vec<String>,
    pub constraints: Vec<String>,
    pub action_constraints: Vec<String>,
    pub symmetry: Option<String>,
    pub view: Option<String>,
    pub alias: Option<String>,
    pub postconditions: Vec<String>,
    pub possible: Vec<String>,
    pub check_deadlock: Option<bool>,
}

fn is_section(s: &str) -> bool {
    matches!(
        s,
        "CONSTANT" | "CONSTANTS" | "INIT" | "NEXT" | "SPECIFICATION" | "INVARIANT" | "INVARIANTS" | "PROPERTY" | "PROPERTIES" | "CONSTRAINT"
            | "CONSTRAINTS" | "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" | "SYMMETRY" | "VIEW" | "CHECK_DEADLOCK" | "ALIAS" | "POSTCONDITION"
            | "POSTCONDITIONS" | "_POSSIBLE" | "_PERIODIC" | "_RL_REWARD"
    )
}

const OPCHARS: &str = "+-*/^&|%$#?@<>:.~=";
fn opcanon(s: &str) -> &str {
    match s {
        "\\circ" => "\\o",
        "\\leq" | "=<" => "<=",
        "\\geq" => ">=",
        "#" | "\\neq" => "/=",
        "\\union" => "\\cup",
        "\\intersect" => "\\cap",
        _ => s,
    }
}

#[derive(PartialEq, Clone, Copy)]
enum CT {
    Id,
    Num,
    Str,
    Sym,
    Eof,
}
struct CTok {
    t: CT,
    v: String,
    line: u32,
}

fn normalize_line_endings(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut chars = src.chars().peekable();
    while let Some(c) = chars.next() {
        if c == '\r' {
            if chars.peek() == Some(&'\n') {
                chars.next();
            }
            out.push('\n');
        } else {
            out.push(c);
        }
    }
    out
}

fn tokenize(src: &str) -> R<Vec<CTok>> {
    let normalized = normalize_line_endings(src);
    let s: Vec<char> = normalized.chars().collect();
    let n = s.len();
    let at = |i: usize| -> char { if i < n { s[i] } else { '\0' } };
    let mut out = vec![];
    let (mut i, mut line) = (0usize, 1u32);
    while i < n {
        let c = s[i];
        if c == '\n' {
            line += 1;
            i += 1;
            continue;
        }
        if c.is_whitespace() {
            i += 1;
            continue;
        }
        if c == '\\' && at(i + 1) == '*' {
            while i < n && s[i] != '\n' {
                i += 1;
            }
            continue;
        }
        if c == '(' && at(i + 1) == '*' {
            let start_line = line;
            let mut depth = 1usize;
            i += 2;
            while i < n && depth > 0 {
                if s[i] == '\n' {
                    line += 1;
                }
                if s[i] == '(' && at(i + 1) == '*' {
                    depth += 1;
                    i += 2;
                } else if s[i] == '*' && at(i + 1) == ')' {
                    depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            if depth > 0 {
                return err(
                    "config",
                    format!("TLC found an error in the configuration file at line {}\nUnterminated block comment starting at line {}.", line, start_line),
                );
            }
            continue;
        }
        if c == '"' {
            let start_line = line;
            let mut j = i + 1;
            let mut st = String::new();
            let mut closed = false;
            while j < n {
                let ch = s[j];
                if ch == '"' {
                    closed = true;
                    j += 1;
                    break;
                }
                if ch == '\n' || ch == '\r' {
                    return err(
                        "config",
                        format!("TLC found an error in the configuration file at line {}\nUnterminated string literal.", start_line),
                    );
                }
                if ch == '\\' {
                    // Matches Java TLC ModelConfig.parseValue (EC 5007): escape sequences are rejected in .cfg strings.
                    return err(
                        "config",
                        format!("TLC found an error in the configuration file:\nescape sequences are not supported in strings at line {}.", start_line),
                    );
                }
                st.push(ch);
                j += 1;
            }
            if !closed {
                return err(
                    "config",
                    format!("TLC found an error in the configuration file at line {}\nUnterminated string literal.", start_line),
                );
            }
            out.push(CTok { t: CT::Str, v: st, line: start_line });
            i = j;
            continue;
        }
        // /^-?\d+(?![A-Za-z_])/
        {
            let mut j = i;
            if at(j) == '-' {
                j += 1;
            }
            let ds = j;
            while at(j).is_ascii_digit() {
                j += 1;
            }
            if j > ds {
                let follow = at(j);
                if follow.is_ascii_alphabetic() || follow == '_' {
                    j -= 1; // backtrack one digit: the lookahead then sees a digit
                }
                if j > ds {
                    out.push(CTok { t: CT::Num, v: s[i..j].iter().collect(), line });
                    i = j;
                    continue;
                }
            }
        }
        if c.is_ascii_alphanumeric() || c == '_' || c == '!' {
            let mut j = i;
            while at(j).is_ascii_alphanumeric() || at(j) == '_' || at(j) == '!' {
                j += 1;
            }
            out.push(CTok { t: CT::Id, v: s[i..j].iter().collect(), line });
            i = j;
            continue;
        }
        if c == '<' && at(i + 1) == '-' {
            out.push(CTok { t: CT::Sym, v: "<-".into(), line });
            i += 2;
            continue;
        }
        // operator symbols (e.g. `++ <- PlusPlus`, `\o <- +`)
        if c == '\\' && at(i + 1).is_ascii_alphabetic() {
            let mut j = i + 1;
            while at(j).is_ascii_alphabetic() {
                j += 1;
            }
            let w: String = s[i..j].iter().collect();
            out.push(CTok { t: CT::Id, v: opcanon(&w).to_string(), line });
            i = j;
            continue;
        }
        if c != '=' && OPCHARS.contains(c) {
            let mut j = i;
            while j < n && OPCHARS.contains(s[j]) && !(s[j] == '<' && at(j + 1) == '-' && j > i) {
                j += 1;
            }
            let sym: String = s[i..j].iter().collect();
            if sym != "<" || at(j) != '-' {
                out.push(CTok { t: CT::Id, v: opcanon(&sym).to_string(), line });
                i = j;
                continue;
            }
        }
        out.push(CTok { t: CT::Sym, v: c.to_string(), line });
        i += 1;
    }
    out.push(CTok { t: CT::Eof, v: "<EOF>".into(), line });
    Ok(out)
}

struct P {
    toks: Vec<CTok>,
    p: usize,
}
impl P {
    fn fail<T>(&self, msg: String) -> R<T> {
        err("config", format!("TLC found an error in the configuration file at line {}\n{}", self.toks[self.p.min(self.toks.len() - 1)].line, msg))
    }
    fn t(&self) -> &CTok {
        &self.toks[self.p.min(self.toks.len() - 1)]
    }
    fn is_sym(&self, v: &str) -> bool {
        self.t().t == CT::Sym && self.t().v == v
    }
    fn is_sec(&self) -> bool {
        self.t().t == CT::Id && is_section(&self.t().v)
    }
    fn parse_value(&mut self) -> R<Value> {
        let (t, v) = (self.t().t, self.t().v.clone());
        self.p += 1;
        match t {
            CT::Num => {
                return match v.parse::<i32>() {
                    Ok(n) => Ok(Value::Int(n as i64)),
                    Err(_) => {
                        self.p -= 1;
                        self.fail(format!("Integer constant '{}' is out of 32-bit signed integer range (-2147483648..=2147483647)", v))
                    }
                };
            }
            CT::Str => return Ok(Value::Str(str_id(&v))),
            CT::Id => {
                return Ok(match v.as_str() {
                    "TRUE" => Value::Bool(true),
                    "FALSE" => Value::Bool(false),
                    _ => Value::Model(model_value(&v)),
                })
            }
            CT::Sym if v == "{" => {
                let mut items = vec![];
                if self.is_sym("}") {
                    self.p += 1;
                    return mk_set(items);
                }
                loop {
                    items.push(self.parse_value()?);
                    if self.is_sym("}") {
                        self.p += 1;
                        break;
                    }
                    if !self.is_sym(",") {
                        return self.fail(format!("Expected ',' or '}}' but found '{}'", self.t().v));
                    }
                    self.p += 1;
                }
                return mk_set(items);
            }
            _ => {}
        }
        self.p -= 1;
        self.fail(format!("Unexpected token '{}' in a constant value", v))
    }
    fn names(&mut self, into: &mut Vec<String>) {
        while self.t().t == CT::Id && !self.is_sec() {
            into.push(self.t().v.clone());
            self.p += 1;
        }
    }
    fn one(&mut self, what: &str) -> R<String> {
        if self.t().t != CT::Id || self.is_sec() {
            return self.fail(format!("Expected an identifier after {}", what));
        }
        let v = self.t().v.clone();
        self.p += 1;
        Ok(v)
    }
    fn module_opt(&mut self) -> R<Option<String>> {
        if self.is_sym("[") {
            self.p += 1;
            if self.t().t == CT::Eof || self.is_sym("]") {
                return self.fail("Expected a module name inside '[...]'".into());
            }
            let m = self.t().v.clone();
            self.p += 1;
            if !self.is_sym("]") {
                return self.fail(format!("Expected ']' after module name '{}' but found '{}'", m, self.t().v));
            }
            self.p += 1;
            return Ok(Some(m));
        }
        Ok(None)
    }
}

fn set_once<T>(slot: &mut Option<T>, val: T, kw: &'static str, line: u32, seen: &mut std::collections::HashMap<&'static str, u32>) -> R<()> {
    if let Some(&prev_line) = seen.get(kw) {
        return err(
            "config",
            format!("TLC found an error in the configuration file at line {}\nThe keyword {} appeared twice (first at line {}).", line, kw, prev_line),
        );
    }
    seen.insert(kw, line);
    *slot = Some(val);
    Ok(())
}

pub fn parse_config(src: &str) -> R<Config> {
    let mut p = P { toks: tokenize(src)?, p: 0 };
    let mut cfg = Config::default();
    let mut seen_singletons: std::collections::HashMap<&'static str, u32> = std::collections::HashMap::new();
    while p.t().t != CT::Eof {
        let kw_line = p.t().line;
        let kw = p.t().v.clone();
        if !p.is_sec() {
            return p.fail(format!("Unexpected token '{}'; expected a configuration keyword", kw));
        }
        p.p += 1;
        match kw.as_str() {
            "CONSTANT" | "CONSTANTS" => {
                while p.t().t == CT::Id && !p.is_sec() {
                    let name = p.t().v.clone();
                    p.p += 1;
                    let mut args = None;
                    if p.is_sym("(") {
                        p.p += 1;
                        let mut a = vec![];
                        loop {
                            a.push(p.parse_value()?);
                            if p.is_sym(")") {
                                p.p += 1;
                                break;
                            }
                            if !p.is_sym(",") {
                                return p.fail(format!("Expected ',' or ')' but found '{}'", p.t().v));
                            }
                            p.p += 1;
                        }
                        args = Some(a);
                    }
                    if p.is_sym("=") {
                        p.p += 1;
                        let module = p.module_opt()?;
                        let value = p.parse_value()?;
                        cfg.constants.push(ConstDef { name, value: Some(value), subst: None, module, args });
                    } else if p.is_sym("<-") {
                        if args.is_some() {
                            return p.fail(format!("Expected '=' after parameterized constant {} but found '<-'", name));
                        }
                        p.p += 1;
                        let module = p.module_opt()?;
                        if p.t().t == CT::Eof || p.is_sec() {
                            return p.fail(format!("Expected a replacement name after '<-' for constant {}", name));
                        }
                        let subst = p.t().v.clone();
                        p.p += 1;
                        cfg.constants.push(ConstDef { name, value: None, subst: Some(subst), module, args: None });
                    } else {
                        return p.fail(format!("Expected '=' or '<-' after constant {} but found '{}'", name, p.t().v));
                    }
                }
            }
            "INIT" => {
                let v = p.one("INIT")?;
                set_once(&mut cfg.init, v, "INIT", kw_line, &mut seen_singletons)?;
            }
            "NEXT" => {
                let v = p.one("NEXT")?;
                set_once(&mut cfg.next, v, "NEXT", kw_line, &mut seen_singletons)?;
            }
            "SPECIFICATION" => {
                let v = p.one("SPECIFICATION")?;
                set_once(&mut cfg.spec, v, "SPECIFICATION", kw_line, &mut seen_singletons)?;
            }
            "INVARIANT" | "INVARIANTS" => p.names(&mut cfg.invariants),
            "PROPERTY" | "PROPERTIES" => p.names(&mut cfg.properties),
            "CONSTRAINT" | "CONSTRAINTS" => p.names(&mut cfg.constraints),
            "ACTION_CONSTRAINT" | "ACTION_CONSTRAINTS" => p.names(&mut cfg.action_constraints),
            "SYMMETRY" => {
                let v = p.one("SYMMETRY")?;
                set_once(&mut cfg.symmetry, v, "SYMMETRY", kw_line, &mut seen_singletons)?;
            }
            "VIEW" => {
                let v = p.one("VIEW")?;
                set_once(&mut cfg.view, v, "VIEW", kw_line, &mut seen_singletons)?;
            }
            "ALIAS" => {
                let v = p.one("ALIAS")?;
                set_once(&mut cfg.alias, v, "ALIAS", kw_line, &mut seen_singletons)?;
            }
            "POSTCONDITION" | "POSTCONDITIONS" => p.names(&mut cfg.postconditions),
            "_POSSIBLE" => p.names(&mut cfg.possible),
            "CHECK_DEADLOCK" => {
                let tok = p.t();
                if tok.t == CT::Eof {
                    return err(
                        "config",
                        format!("TLC found an error in the configuration file at line {}\nExpected TRUE or FALSE after CHECK_DEADLOCK.", kw_line),
                    );
                }
                let val = match (tok.t, tok.v.as_str()) {
                    (CT::Id, "TRUE") => true,
                    (CT::Id, "FALSE") => false,
                    _ => {
                        return p.fail(format!("It was expecting TRUE or FALSE after CHECK_DEADLOCK, but found '{}'.", tok.v));
                    }
                };
                p.p += 1;
                set_once(&mut cfg.check_deadlock, val, "CHECK_DEADLOCK", kw_line, &mut seen_singletons)?;
            }
            "_PERIODIC" | "_RL_REWARD" => {
                return err(
                    "config",
                    format!("TLC found an error in the configuration file at line {}\nConfiguration directive '{}' is not supported by fasttlc.", kw_line, kw),
                );
            }
            _ => {
                return err(
                    "config",
                    format!("TLC found an error in the configuration file at line {}\nUnexpected configuration keyword '{}'.", kw_line, kw),
                );
            }
        }
    }
    Ok(cfg)
}
