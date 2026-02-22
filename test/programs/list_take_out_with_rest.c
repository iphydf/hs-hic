typedef struct Entry Entry;

struct Entry {
    uint32_t key;
    uint8_t *_Nullable data;
    Entry *_Nullable next;
};

typedef struct Table {
    Entry *_Nullable head;
} Table;

bool table_add(Table *_Nonnull table, uint32_t key)
{
    Entry *entry = (Entry *)calloc(1, sizeof(Entry));
    if (entry == nullptr) {
        return false;
    }
    entry->key = key;
    entry->data = (uint8_t *)malloc(4);
    entry->next = table->head;
    table->head = entry;
    return true;
}

void table_clear(Table *_Nonnull table)
{
    while (table->head != nullptr) {
        Entry *entry = table->head;
        table->head = entry->next;
        free(entry->data);
        free(entry);
    }
}

void f(Table *_Nonnull a, Table *_Nonnull b) // error: b->head->..->next may point to a node that another link points to in the list of Entry
{
    Entry *e = a->head;
    if (e != nullptr) {
        a->head = e->next;
        b->head = e;
    }
}
